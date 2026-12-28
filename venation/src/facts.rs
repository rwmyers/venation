//! What a scanner reports about each source file.
//!
//! These are plain facts, in terms that every language can map to. A scanner takes them from the
//! syntax alone, and `link` joins them across files into the graph. Full names have `::` between
//! their parts in every language.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// Everything that's needed to make a graph.
#[derive(Deserialize, Serialize, Debug, Clone, PartialEq)]
pub struct Facts {
    pub project: String,
    pub commit: Option<String>,
    pub languages: Vec<Language>,
    /// In the order of the graph's `files`.
    pub files: Vec<File>,
}

impl Facts {
    /// Whether every position and language in it exists.
    pub(crate) fn check(&self) -> Result<(), String> {
        for file in &self.files {
            let count = file.types.len();
            let fail = |what: &str| Err(format!("{}: {what}", file.path));
            if !self.languages.iter().any(|language| language.name == file.language) {
                return fail("its language isn't listed");
            }
            let of_functions = file.functions.iter().filter_map(|decl| decl.owner.as_ref());
            let owners = of_functions.chain(file.heritage.iter().map(|heritage| &heritage.owner));
            let owners = owners.filter_map(|owner| match owner {
                Owner::Class(owner) => Some(*owner),
                Owner::Type(_) => None,
            });
            let of_types = file.types.iter().filter_map(|decl| decl.owner);
            if owners.chain(of_types).chain(file.fields.iter().map(|decl| decl.owner)).any(|owner| owner >= count) {
                return fail("an owner isn't in its `types`");
            }
            for decl in &file.types {
                // Every type has fewer than `count` others around it
                let around = std::iter::successors(decl.owner, |owner| file.types[*owner].owner);
                if around.take(count).count() == count {
                    return fail(&format!("{} is inside itself", decl.full));
                }
            }
        }
        Ok(())
    }
}

#[derive(Deserialize, Serialize, Debug, Clone, PartialEq)]
pub struct Language {
    pub name: String,
    /// Overriding a virtual method makes it virtual too.
    #[serde(default)]
    pub override_is_virtual: bool,
    /// Library methods whose result has a known relation to what they're called on.
    #[serde(default)]
    pub library: HashMap<String, Relation>,
}

#[derive(Deserialize, Clone, Copy, PartialEq, Serialize, Debug)]
#[serde(rename_all = "lowercase")]
pub enum Relation {
    Same,
    Element,
}

#[derive(Deserialize, Default, Serialize, Debug, Clone, PartialEq)]
#[serde(default)]
pub struct File {
    pub path: String,
    pub language: String,
    pub parse_errors: u64,
    pub types: Vec<TypeDecl>,
    pub fields: Vec<FieldDecl>,
    pub functions: Vec<FuncDecl>,
    pub heritage: Vec<Heritage>,
    /// Full name, then the type.
    pub type_aliases: Vec<(String, Type)>,
    /// Full name, then another name.
    pub name_aliases: Vec<(String, Ref)>,
    /// Names in the second also exist in the first.
    pub globs: Vec<(String, Ref)>,
    /// Outside any class or function.
    pub variables: Vec<(String, Type)>,
}

// ---- Names and types ----

/// A name as the code writes it, with the full names it could stand for.
#[derive(Deserialize, Default, Debug, Clone, Serialize, PartialEq)]
#[serde(default)]
pub struct Ref {
    pub text: String,
    /// Tried in order. The first that exists wins.
    pub candidates: Vec<String>,
    /// If none exists, accept any full name that ends in `text`.
    pub loose: bool,
}

#[derive(Deserialize, Default, Debug, Clone, Serialize, PartialEq)]
#[serde(default)]
pub struct Type {
    pub text: String,
    #[serde(rename = "ref")]
    pub name: Option<Ref>,
    /// Every type written inside this one.
    pub parts: Vec<Type>,
    /// A pointer or reference leads here.
    pub through: Option<Box<Type>>,
    /// What looping, indexing or unwrapping gives.
    pub element: Option<Box<Type>>,
    /// Set for a generic type: what it has to fit.
    pub bounds: Option<Vec<Type>>,
    pub is_self: bool,
    /// Methods that the pointer itself answers.
    pub hides: Vec<String>,
}

// ---- Expressions, only as far as they help find out what a call reaches ----

#[derive(Deserialize, Serialize, Debug, Clone, PartialEq)]
pub enum Expr {
    Name {
        name: String,
        #[serde(default, rename = "ref")]
        full: Option<Ref>,
        /// It may also be a member of the class the code is in.
        #[serde(default)]
        implicit: bool,
    },
    This,
    Member {
        of: Box<Expr>,
        name: String,
    },
    /// `Type::name` or `module::name`
    Scoped {
        r#type: Type,
        name: String,
        #[serde(rename = "ref")]
        full: Ref,
        /// It names one method, so no subclass can run instead.
        #[serde(default)]
        exact: bool,
    },
    /// An expression whose type is written out, such as a cast.
    Typed { r#type: Type },
    /// Creating an object of a type that is written out.
    New { r#type: Type },
    Element { of: Box<Expr> },
    Call { func: Box<Expr> },
    Unknown,
}

// ---- Steps in a body ----

#[derive(Deserialize, Serialize, Debug, Clone, PartialEq)]
pub enum Step {
    Call {
        line: u64,
        text: String,
        call: Expr,
        /// Leave it out if no target is found.
        #[serde(default)]
        if_found: bool,
    },
    If {
        line: u64,
        condition: String,
        #[serde(default)]
        then: Vec<Step>,
        #[serde(default)]
        otherwise: Vec<Step>,
    },
    Loop {
        line: u64,
        text: String,
        #[serde(default)]
        body: Vec<Step>,
    },
    Switch {
        line: u64,
        on: String,
        #[serde(default)]
        cases: Vec<(String, Vec<Step>)>,
    },
    Try {
        line: u64,
        #[serde(default)]
        body: Vec<Step>,
        #[serde(default)]
        handlers: Vec<(String, Vec<Step>)>,
    },
    Closure {
        line: u64,
        text: String,
        #[serde(default)]
        body: Vec<Step>,
    },
    Return {
        line: u64,
        #[serde(default)]
        text: Option<String>,
    },
    /// Not shown in the graph: a local variable starts here.
    Bind {
        name: String,
        #[serde(default)]
        r#type: Option<Type>,
        #[serde(default)]
        value: Option<Expr>,
    },
    /// Not shown in the graph: local variables inside end with it.
    Block {
        #[serde(default)]
        body: Vec<Step>,
    },
}

// ---- Declarations ----

#[derive(Deserialize, Default, Serialize, Debug, Clone, PartialEq)]
#[serde(default)]
pub struct TypeDecl {
    pub full: String,
    pub name: String,
    pub form: String,
    pub line: u64,
    pub end: u64,
    pub namespace: String,
    /// Its position in the file's `types`.
    pub owner: Option<usize>,
    pub visibility: Option<String>,
    /// The name of its constructor method, if the language has them.
    pub constructor: Option<String>,
    /// Its documentation comment, without the comment marks.
    pub doc: Option<String>,
}

#[derive(Deserialize, Default, Serialize, Debug, Clone, PartialEq)]
#[serde(default)]
pub struct FieldDecl {
    /// Its position in the file's `types`.
    pub owner: usize,
    pub name: String,
    pub line: u64,
    pub end: u64,
    pub visibility: String,
    pub r#type: Option<Type>,
    /// Its documentation comment, without the comment marks.
    pub doc: Option<String>,
}

#[derive(Deserialize, Default, Serialize, Debug, Clone, PartialEq)]
#[serde(default)]
pub struct Param {
    pub name: Option<String>,
    pub r#type: Option<Type>,
}

/// Whose a method or a base class is.
#[derive(Deserialize, Serialize, Debug, Clone, PartialEq)]
#[serde(rename_all = "lowercase")]
pub enum Owner {
    /// Its position in the file's `types`.
    Class(usize),
    /// It's only named here.
    Type(Type),
}

#[derive(Deserialize, Default, Serialize, Debug, Clone, PartialEq)]
#[serde(default)]
pub struct FuncDecl {
    pub name: String,
    pub line: u64,
    pub end: u64,
    /// `declaration` or `definition`
    pub role: String,
    pub params: Vec<Param>,
    pub owner: Option<Owner>,
    /// For functions outside a class.
    pub namespace: String,
    /// Set if the method comes from a trait.
    pub r#trait: String,
    /// Tells apart methods that differ in more than parameters.
    pub suffix: String,
    pub returns: Option<Type>,
    pub visibility: Option<String>,
    pub r#virtual: bool,
    pub r#abstract: bool,
    pub r#static: bool,
    /// Matches a declaration with its definition. Left out, it's the types of the parameters.
    pub signature: Option<Vec<String>>,
    pub body: Option<Vec<Step>>,
    /// Its documentation comment, without the comment marks.
    pub doc: Option<String>,
}

/// `owner` inherits from or implements `type`.
#[derive(Deserialize, Serialize, Debug, Clone, PartialEq)]
pub struct Heritage {
    pub owner: Owner,
    pub r#type: Type,
    pub kind: String,
}
