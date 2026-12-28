//! Joins the facts from all files into one graph. Knows nothing about any language.
//!
//! `lookup` finds what a name leads to, and the proven rules in `core/` decide which targets a
//! call gets and how certain it is.

mod body;

use crate::facts::{self, Facts, FuncDecl, Owner, TypeDecl};
use crate::graph::{self, Graph, Link, Sure};
use crate::lookup::{self, Memo, Names, Reach, Value};
use body::{Body, Outside};
use std::collections::{HashMap, HashSet};
use venation_core::calls::{self, Found, Program, Reason};
use venation_core::graph::Certainty;

struct Class<'a> {
    decl: &'a TypeDecl,
    file: &'a str,
    id: String,
    owner: Option<usize>,
    fields: Vec<Field<'a>>,
    methods: Vec<usize>,
    bases: Vec<usize>,
}

struct Field<'a> {
    decl: &'a facts::FieldDecl,
    file: &'a str,
    id: String,
}

/// One place where a function appears.
#[derive(Clone, Copy)]
struct Place<'a> {
    file: &'a str,
    /// Its position among the file's functions.
    order: usize,
    decl: &'a FuncDecl,
}

/// A method, or a function outside any class. Its declaration and definition are one.
struct Function<'a> {
    /// Declarations come first.
    places: Vec<Place<'a>>,
    owner: Option<usize>,
    full: String,
    id: String,
}

impl<'a> Function<'a> {
    fn main(&self) -> &'a FuncDecl {
        self.places[0].decl
    }
}

/// The targets of a call, and what's known about its result.
struct Called<'a> {
    targets: Vec<usize>,
    sure: Sure,
    result: Value<'a>,
}

impl<'a> Called<'a> {
    fn unknown(result: Value<'a>) -> Self {
        Called { targets: Vec::new(), sure: Sure { certainty: "unknown", why: None }, result }
    }
}

/// All files of one language. Ids never cross languages.
struct Linker<'a> {
    language: &'a facts::Language,
    files: Vec<&'a facts::File>,
    names: Names<'a>,
    classes: Vec<Class<'a>>,
    /// The first class of each file.
    starts: Vec<usize>,
    functions: Vec<Function<'a>>,
    /// Functions outside any class, by full name.
    free: HashMap<String, Vec<usize>>,
    /// What the proven rules need. It has the functions in the order of their ids.
    program: Program,
    /// The function at each position in `program`, and the other way round.
    by_id: Vec<usize>,
    position: Vec<usize>,
    links: Vec<Link>,
    outside: Memo<'a, Outside>,
    variables: Memo<'a, &'a facts::Type>,
}

/// Links the facts. The error says what's wrong with them.
pub fn link(facts: &Facts) -> Result<Graph, String> {
    facts.check()?;
    let mut languages: Vec<_> = facts.languages.iter().collect();
    languages.sort_by_key(|language| &language.name);
    let (mut items, mut links, mut bodies) = (Vec::new(), Vec::new(), Vec::new());
    for language in languages {
        let mut linker = Linker::new(language, facts.files.iter().filter(|file| file.language == language.name).collect());
        linker.link_types();
        linker.number();
        linker.link_fields();
        bodies.extend(linker.read_bodies());
        items.extend(linker.items());
        links.append(&mut linker.links);
    }
    links.sort_by(|a: &Link, b| link_order(a).cmp(&link_order(b)));
    let mut seen = HashSet::new();
    links.retain(|link| seen.insert(link.clone()));
    bodies.sort_by(|a: &(String, _), b| a.0.cmp(&b.0));
    let files = facts.files.iter().map(|file| graph::File {
        path: file.path.clone(),
        language: file.language.clone(),
        parse_errors: file.parse_errors,
    });
    Ok(Graph {
        format: "venation",
        version: 1,
        project: facts.project.clone(),
        commit: facts.commit.clone(),
        files: files.collect(),
        items,
        links,
        bodies,
    })
}

fn link_order(link: &Link) -> [&str; 5] {
    [
        &link.from,
        &link.kind,
        link.to.as_deref().unwrap_or(""),
        link.via.as_deref().unwrap_or(""),
        link.text.as_deref().unwrap_or(""),
    ]
}

/// Gives entries that share an id different ones, by adding the file.
fn tell_apart<'b>(mut entries: Vec<(&'b mut String, &'b str)>) {
    let mut groups: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, (id, _)) in entries.iter().enumerate() {
        groups.entry(id.to_string()).or_default().push(i);
    }
    for group in groups.into_values().filter(|group| group.len() > 1) {
        let mut seen: HashMap<&str, usize> = HashMap::new();
        for i in group {
            let (id, file) = &mut entries[i];
            let times = seen.entry(file).or_default();
            *times += 1;
            match *times {
                1 => id.push_str(&format!(" [{file}]")),
                again => id.push_str(&format!(" [{file}#{again}]")),
            }
        }
    }
}

/// The types of the parameters, which tell functions with the same name apart.
fn param_types(decl: &FuncDecl, unknown: &str) -> Vec<String> {
    let text = |param: &facts::Param| param.r#type.as_ref().map_or(unknown, |kind| &kind.text).to_string();
    decl.params.iter().map(text).collect()
}

fn filled(text: &str) -> Option<String> {
    (!text.is_empty()).then(|| text.to_string())
}

impl<'a> Linker<'a> {
    // ---- First pass: what exists ----

    fn new(language: &'a facts::Language, files: Vec<&'a facts::File>) -> Self {
        let mut linker = Linker {
            language,
            files,
            names: Names::default(),
            classes: Vec::new(),
            starts: Vec::new(),
            functions: Vec::new(),
            free: HashMap::new(),
            program: Program { classes: Vec::new(), functions: Vec::new(), overriding_makes_virtual: false },
            by_id: Vec::new(),
            position: Vec::new(),
            links: Vec::new(),
            outside: Memo::default(),
            variables: Memo::default(),
        };
        linker.collect();
        linker.join_functions();
        linker
    }

    fn collect(&mut self) {
        let names = &mut self.names;
        for file in &self.files {
            let start = self.classes.len();
            self.starts.push(start);
            for decl in &file.types {
                names.classes.or_add(&decl.full, Vec::new).push(self.classes.len());
                names.file_of.push(&file.path);
                self.classes.push(Class {
                    decl,
                    file: &file.path,
                    id: format!("{}:{}", self.language.name, decl.full),
                    owner: decl.owner.map(|owner| start + owner),
                    fields: Vec::new(),
                    methods: Vec::new(),
                    bases: Vec::new(),
                });
            }
            for (full, kind) in &file.type_aliases {
                names.type_aliases.or_add(full, || kind);
            }
            for (full, name) in &file.name_aliases {
                names.name_aliases.entry(full).or_insert(name);
            }
            for (full, kind) in &file.variables {
                names.variables.entry(full).or_insert(kind);
            }
            for (scope, name) in &file.globs {
                names.globs.entry(scope).or_default().push(name);
            }
        }
        tell_apart(self.classes.iter_mut().map(|class| (&mut class.id, class.file)).collect());
        for (file, start) in self.files.iter().zip(&self.starts) {
            for decl in &file.fields {
                let owner = &mut self.classes[start + decl.owner];
                let id = format!("{}::{}", owner.id, decl.name);
                owner.fields.push(Field { decl, file: &file.path, id });
            }
        }
        for class in &mut self.classes {
            tell_apart(class.fields.iter_mut().map(|field| (&mut field.id, field.file)).collect());
        }
    }

    /// A declaration and its definition become one function.
    fn join_functions(&mut self) {
        let declared: HashSet<(&str, &str)> = self
            .files
            .iter()
            .flat_map(|file| &file.functions)
            .filter(|decl| decl.owner.is_none())
            .map(|decl| (&*decl.namespace, &*decl.name))
            .collect();
        // The same class, full name, trait and suffix
        type Group<'a> = (Option<usize>, String, &'a str, &'a str);
        let mut groups: Vec<Vec<Place>> = Vec::new();
        let mut group_of: HashMap<Group, usize> = HashMap::new();
        for (i, file) in self.files.iter().enumerate() {
            for (order, decl) in file.functions.iter().enumerate() {
                let (owner, full) = self.owner_of(decl, i, &declared);
                let group = *group_of.entry((owner, full, &decl.r#trait, &decl.suffix)).or_insert_with(|| {
                    groups.push(Vec::new());
                    groups.len() - 1
                });
                groups[group].push(Place { file: &file.path, order, decl });
            }
        }
        for ((owner, full, _, _), group) in group_of {
            for mut places in join(&groups[group]) {
                places.sort_by_key(|place| (place.decl.role != "declaration", place.file, place.order));
                self.functions.push(Function { places, owner, full: full.clone(), id: String::new() });
            }
        }
        self.functions.sort_by_key(|function| (function.places[0].file, function.places[0].order));
        for (i, function) in self.functions.iter_mut().enumerate() {
            let decl = function.main();
            let types = param_types(decl, "?").join(", ");
            let start = match function.owner {
                Some(owner) => {
                    self.classes[owner].methods.push(i);
                    let middle = if decl.r#trait.is_empty() { "" } else { "::" };
                    format!("{}::{}{middle}{}", self.classes[owner].id, decl.r#trait, decl.name)
                }
                None => {
                    self.free.entry(function.full.clone()).or_default().push(i);
                    format!("{}:{}", self.language.name, function.full)
                }
            };
            function.id = format!("{start}({types}){}", decl.suffix);
        }
        let entries = self.functions.iter_mut();
        tell_apart(entries.map(|function| (&mut function.id, function.places[function.places.len() - 1].file)).collect());
    }

    /// The class a function is in, and its full name.
    fn owner_of(&self, decl: &'a FuncDecl, file: usize, declared: &HashSet<(&str, &str)>) -> (Option<usize>, String) {
        let name = &decl.name;
        let start = if decl.namespace.is_empty() { String::new() } else { format!("{}::", decl.namespace) };
        let kind = match &decl.owner {
            None => return (None, format!("{start}{name}")),
            Some(Owner::Class(owner)) => {
                let owner = self.starts[file] + owner;
                return (Some(owner), format!("{}::{name}", self.classes[owner].decl.full));
            }
            Some(Owner::Type(kind)) => kind,
        };
        let path = &self.files[file].path;
        let found = self.names.reach(&Value::Typed { kind, me: None }, path);
        if !found.generic {
            if let Some(owner) = self.nearest(&found.classes, path) {
                return (Some(owner), format!("{}::{name}", self.classes[owner].decl.full));
            }
        }
        // Not a class in this project, so it's a namespace, or a type from a library
        if decl.r#trait.is_empty() {
            let candidates = kind.name.iter().flat_map(|name| &name.candidates);
            if let Some(namespace) = candidates.into_iter().find(|full| declared.contains(&(full.as_str(), name.as_str()))) {
                return (None, format!("{namespace}::{name}"));
            }
            return (None, format!("{start}{}::{name}", kind.text));
        }
        (None, format!("{start}{}::{}::{name}", kind.text, decl.r#trait))
    }

    /// Of several classes with the same name, the one a file most likely means.
    fn nearest(&self, classes: &[usize], file: &str) -> Option<usize> {
        let here = Path::of(file);
        classes.iter().copied().min_by_key(|class| {
            let there = Path::of(self.classes[*class].file);
            (self.classes[*class].file != file, there != here, there.folder != here.folder)
        })
    }

    // ---- Links ----

    fn link_types(&mut self) {
        for (i, file) in self.files.clone().into_iter().enumerate() {
            for heritage in &file.heritage {
                let owner = match &heritage.owner {
                    Owner::Class(owner) => Some(self.starts[i] + owner),
                    Owner::Type(kind) => {
                        let found = self.names.reach(&Value::Typed { kind, me: None }, &file.path);
                        if found.generic { None } else { self.nearest(&found.classes, &file.path) }
                    }
                };
                let Some(owner) = owner else { continue };
                let to = self.names.reach(&Value::Typed { kind: &heritage.r#type, me: Some(owner) }, &file.path);
                let link = |to, text, sure| Link {
                    kind: heritage.kind.clone(),
                    from: self.classes[owner].id.clone(),
                    to,
                    text,
                    via: None,
                    sure,
                };
                let sure = self.sure_of(&to);
                let links: Vec<_> = if to.classes.is_empty() {
                    vec![link(None, Some(heritage.r#type.text.clone()), sure)]
                } else {
                    to.classes.iter().map(|class| link(Some(self.classes[*class].id.clone()), None, sure.clone())).collect()
                };
                self.links.extend(links);
                for class in to.classes {
                    if class != owner && !self.classes[owner].bases.contains(&class) {
                        self.classes[owner].bases.push(class);
                    }
                }
            }
        }
    }

    /// Gives the proven rules what they need, in numbers.
    fn number(&mut self) {
        self.by_id = (0..self.functions.len()).collect();
        self.by_id.sort_by_key(|function| &self.functions[*function].id);
        self.position = vec![0; self.functions.len()];
        for (position, function) in self.by_id.iter().enumerate() {
            self.position[*function] = position;
        }
        let mut numbers: HashMap<&str, usize> = HashMap::new();
        let mut number = |text: &'a str| {
            let next = numbers.len();
            *numbers.entry(text).or_insert(next)
        };
        let functions = self.by_id.iter().map(|function| {
            let function = &self.functions[*function];
            let decl = function.main();
            calls::Function {
                owner: function.owner,
                name: number(&decl.name),
                params: decl.params.len(),
                suffix: number(&decl.suffix),
                is_virtual: function.places.iter().any(|place| place.decl.r#virtual),
                is_static: decl.r#static,
            }
        });
        self.program = Program {
            functions: functions.collect(),
            classes: self.classes.iter().map(|class| calls::Class { bases: class.bases.clone() }).collect(),
            overriding_makes_virtual: self.language.override_is_virtual,
        };
    }

    fn is_virtual(&self, function: usize) -> bool {
        calls::is_virtual(&self.program, &self.program.functions[self.position[function]])
    }

    fn sure(&self, certainty: Certainty, reason: Option<Reason>) -> Sure {
        let why = reason.map(|reason| match reason {
            Reason::Virtual => "virtual",
            Reason::Several => "several",
            Reason::Ending => "ending",
            Reason::Generic => "generic",
        });
        let certainty = match certainty {
            Certainty::Certain => "certain",
            Certainty::Guessed => "guessed",
            Certainty::Unknown => "unknown",
        };
        Sure { certainty, why }
    }

    fn sure_of(&self, reach: &Reach) -> Sure {
        let (certainty, reason) = calls::decide_link(reach.classes.len(), reach.generic, reach.by_ending);
        self.sure(certainty, reason)
    }

    /// The classes that a type names, and how sure each one is.
    fn mentions(&self, kind: &'a facts::Type, me: Option<usize>, file: &str) -> Vec<(usize, Sure)> {
        let found = self.names.mentions(kind, me, file).into_iter();
        found
            .map(|mention| {
                let (certainty, reason) = calls::decide_link(mention.among, mention.generic, mention.by_ending);
                (mention.class, self.sure(certainty, reason))
            })
            .collect()
    }

    fn uses(&self, from: &str, class: usize, via: Option<&str>, sure: Sure) -> Link {
        Link {
            kind: "uses".into(),
            from: from.into(),
            to: Some(self.classes[class].id.clone()),
            text: None,
            via: via.map(str::to_string),
            sure,
        }
    }

    fn link_fields(&mut self) {
        let mut links = Vec::new();
        for (i, class) in self.classes.iter().enumerate() {
            for field in &class.fields {
                let Some(kind) = &field.decl.r#type else { continue };
                let mut seen = HashSet::new();
                for (target, sure) in self.mentions(kind, Some(i), field.file) {
                    if seen.insert(target) {
                        links.push(self.uses(&class.id, target, Some(&field.id), sure));
                    }
                }
            }
        }
        self.links.extend(links);
    }

    // ---- Second pass: which method each call goes to ----

    fn read_bodies(&mut self) -> Vec<(String, Vec<graph::Step>)> {
        let (mut bodies, mut links) = (Vec::new(), Vec::new());
        for function in &self.functions {
            let defined = function.places.iter().find_map(|place| Some((place, place.decl.body.as_ref()?)));
            let (place, locals) = match defined {
                Some((place, steps)) => {
                    let mut body = Body::new(self, function.owner, *place);
                    let steps = body.steps(steps);
                    if !steps.is_empty() {
                        bodies.push((function.id.clone(), steps));
                    }
                    (place, body.locals)
                }
                None => (&function.places[0], Vec::new()),
            };
            if function.owner.is_none() {
                self.link_function(function, place, locals, &mut links);
            }
        }
        self.links.extend(links);
        bodies
    }

    /// A function has no fields. What it uses is in its parameters and local variables.
    fn link_function(&self, function: &Function<'a>, place: &Place<'a>, locals: Vec<Value<'a>>, links: &mut Vec<Link>) {
        let params = place.decl.params.iter().filter_map(|param| param.r#type.as_ref());
        let params = params.map(|kind| Value::Typed { kind, me: None });
        let mut found: Vec<(usize, Sure)> = Vec::new();
        for value in params.chain(locals) {
            let targets = match value {
                Value::Nothing => continue,
                Value::Typed { kind, me } => self.mentions(kind, me, place.file),
                Value::Known(classes) => {
                    let sure = self.sure_of(&Reach { classes: classes.clone(), ..Reach::default() });
                    classes.into_iter().map(|class| (class, sure.clone())).collect()
                }
            };
            for (class, sure) in targets {
                match found.iter_mut().find(|(known, _)| *known == class) {
                    None => found.push((class, sure)),
                    Some(known) if sure.certainty == "certain" => known.1 = sure,
                    Some(_) => {}
                }
            }
        }
        links.extend(found.into_iter().map(|(class, sure)| self.uses(&function.id, class, None, sure)));
    }

    /// Methods with that name on the class, or else on the nearest base that has one.
    fn methods_named(&self, start: usize, name: &str) -> Vec<usize> {
        let named = |class: usize| {
            let methods = self.classes[class].methods.iter().copied();
            methods.filter(|method| self.functions[*method].main().name == name).collect()
        };
        lookup::methods_named(start, named, |class| &self.classes[class].bases, |method| {
            !self.functions[method].main().r#trait.is_empty()
        })
    }

    /// What's known about a field with that name, on the class or on a base.
    fn field_named(&self, start: usize, name: &str) -> Option<Value<'a>> {
        let (mut classes, mut next) = (vec![start], 0);
        while next < classes.len() {
            let class = &self.classes[classes[next]];
            if let Some(field) = class.fields.iter().find(|field| field.decl.name == name) {
                let me = Some(classes[next]);
                return Some(field.decl.r#type.as_ref().map_or(Value::Nothing, |kind| Value::Typed { kind, me }));
            }
            for base in &class.bases {
                if !classes.contains(base) {
                    classes.push(*base);
                }
            }
            next += 1;
        }
        None
    }

    /// Decides a call, from the functions that its name led to. There has to be at least one.
    fn decide(&self, found: &[usize], receivers: &[usize], by_ending: bool, exact: bool) -> Called<'a> {
        let functions: Vec<_> = found.iter().map(|function| self.position[*function]).collect();
        let first = &self.functions[self.by_id[*functions.iter().min().expect("there's a function")]];
        let returns = |function: &usize| self.functions[*function].main().returns.as_ref();
        let text = |function: &usize| returns(function).map(|kind| &kind.text);
        let result = match &first.main().returns {
            Some(kind) if found.iter().all(|function| text(function) == Some(&kind.text)) => {
                Value::Typed { kind, me: if let [only] = receivers { Some(*only) } else { first.owner } }
            }
            _ => Value::Nothing,
        };
        let answer =
            calls::decide_call(&self.program, &Found { functions, receivers: receivers.to_vec(), exact, by_ending });
        Called {
            targets: answer.targets.into_iter().map(|position| self.by_id[position]).collect(),
            sure: self.sure(answer.certainty, answer.reason),
            result,
        }
    }

    // ---- Output ----

    fn items(&self) -> Vec<graph::Item> {
        let mut items = Vec::new();
        let mut classes: Vec<_> = self.classes.iter().enumerate().collect();
        classes.sort_by_key(|(_, class)| &class.id);
        for (i, class) in classes {
            let decl = class.decl;
            items.push(graph::Item {
                id: class.id.clone(),
                kind: "class",
                name: decl.name.clone(),
                form: Some(decl.form.clone()),
                declared_in: class.owner.map(|owner| self.classes[owner].id.clone()),
                namespace: filled(&decl.namespace),
                visibility: decl.visibility.as_deref().and_then(filled),
                at: vec![place(class.file, decl.line, decl.end, "definition")],
                doc: decl.doc.as_deref().and_then(filled),
                ..graph::Item::default()
            });
            for field in &class.fields {
                let decl = field.decl;
                items.push(graph::Item {
                    id: field.id.clone(),
                    kind: "field",
                    name: decl.name.clone(),
                    declared_in: Some(class.id.clone()),
                    visibility: Some(decl.visibility.clone()),
                    r#type: decl.r#type.as_ref().map(|kind| self.type_item(kind, Some(i), field.file)),
                    at: vec![place(field.file, decl.line, decl.end, "definition")],
                    doc: decl.doc.as_deref().and_then(filled),
                    ..graph::Item::default()
                });
            }
            items.extend(class.methods.iter().map(|method| self.function_item(*method)));
        }
        let free = self.by_id.iter().filter(|function| self.functions[**function].owner.is_none());
        items.extend(free.map(|function| self.function_item(*function)));
        items
    }

    fn type_item(&self, kind: &'a facts::Type, me: Option<usize>, file: &str) -> graph::Type {
        let found = self.names.reach(&Value::Typed { kind, me }, file);
        let item = match found.classes[..] {
            [only] if !found.generic => Some(self.classes[only].id.clone()),
            _ => None,
        };
        graph::Type { text: kind.text.clone(), item }
    }

    fn function_item(&self, i: usize) -> graph::Item {
        let function = &self.functions[i];
        let (main, file) = (function.main(), function.places[0].file);
        let every = || function.places.iter().map(|place| place.decl);
        let type_item = |kind| self.type_item(kind, function.owner, file);
        let is_method = function.owner.is_some();
        let visibility = every().find_map(|decl| decl.visibility.as_deref().and_then(filled));
        let params = main.params.iter().map(|param| graph::Param {
            name: param.name.as_deref().and_then(filled),
            r#type: match &param.r#type {
                Some(kind) => type_item(kind),
                None => graph::Type { text: "?".into(), item: None },
            },
        });
        // A comment in a C++ header counts before one in the .cpp
        let (declared, defined): (Vec<_>, Vec<_>) = every().partition(|decl| decl.role == "declaration");
        let doc = declared.into_iter().chain(defined).find_map(|decl| decl.doc.as_deref().and_then(filled));
        graph::Item {
            id: function.id.clone(),
            kind: if is_method { "method" } else { "function" },
            name: main.name.clone(),
            declared_in: function.owner.map(|owner| self.classes[owner].id.clone()),
            namespace: function.full.rsplit_once("::").and_then(|(start, _)| filled(start)).filter(|_| !is_method),
            visibility: visibility.or_else(|| is_method.then(|| "public".into())),
            r#virtual: is_method.then(|| self.is_virtual(i)),
            r#abstract: every().any(|decl| decl.r#abstract),
            r#static: is_method && every().any(|decl| decl.r#static),
            params: Some(params.collect()),
            returns: every().find_map(|decl| decl.returns.as_ref()).map(type_item),
            at: function.places.iter().map(|p| place(p.file, p.decl.line, p.decl.end, &p.decl.role)).collect(),
            doc,
            ..graph::Item::default()
        }
    }
}

fn place(file: &str, line: u64, end: u64, role: &str) -> graph::Place {
    graph::Place { file: file.into(), line, end: line.max(end), role: role.into() }
}

/// A file's folder and its name without the last extension.
#[derive(PartialEq)]
struct Path<'a> {
    folder: &'a str,
    stem: &'a str,
}

impl<'a> Path<'a> {
    fn of(file: &'a str) -> Self {
        let (folder, name) = file.rsplit_once('/').unwrap_or(("", file));
        let stem = name.rfind('.').map_or(name, |dot| &name[..dot]);
        Path { folder, stem: if stem.trim_start_matches('.').is_empty() { name } else { stem } }
    }
}

/// Puts declarations and definitions of the same function together.
fn join<'a>(places: &[Place<'a>]) -> Vec<Vec<Place<'a>>> {
    let signature = |place: &Place| place.decl.signature.clone().unwrap_or_else(|| param_types(place.decl, ""));
    let mut groups: Vec<(Vec<String>, Vec<Place>)> = Vec::new();
    for place in places {
        let signature = signature(place);
        match groups.iter_mut().find(|(known, _)| *known == signature) {
            Some((_, group)) => group.push(*place),
            None => groups.push((signature, vec![*place])),
        }
    }
    let mut joined = Vec::new();
    // The number of parameters, and the places
    let (mut lone_declared, mut lone_defined) = (Vec::new(), Vec::new());
    for (signature, group) in groups {
        let count = signature.len();
        let role = |role: &str| -> Vec<_> { group.iter().copied().filter(|place| place.decl.role == role).collect() };
        let (mut declared, defined) = (role("declaration"), role("definition"));
        if defined.is_empty() {
            lone_declared.push((count, declared));
        } else if declared.is_empty() {
            lone_defined.extend(defined.into_iter().map(|place| (count, place)));
        } else {
            declared.push(defined[0]);
            joined.push(declared);
            joined.extend(defined[1..].iter().map(|place| vec![*place]));
        }
    }
    // The same parameter types can be spelled differently in two files. Join those too if
    // there's only one way to pair them up.
    for (count, defined) in &lone_defined {
        let fits: Vec<_> = (0..lone_declared.len()).filter(|i| lone_declared[*i].0 == *count).collect();
        let rivals = lone_defined.iter().filter(|(other, _)| other == count).count();
        let mut places = match fits[..] {
            [only] if rivals == 1 => lone_declared.remove(only).1,
            _ => Vec::new(),
        };
        places.push(*defined);
        joined.push(places);
    }
    joined.extend(lone_declared.into_iter().map(|(_, places)| places));
    joined
}
