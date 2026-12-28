//! The graph as `FORMAT.md` has it, and how it's written: one entry per line, so that the file
//! can be read and compared.

use serde::Serialize;
use serde_json::ser::{Formatter, Serializer};
use std::io::{self, Write};

#[derive(Debug)]
pub struct Graph {
    pub format: &'static str,
    pub version: u32,
    pub project: String,
    pub commit: Option<String>,
    pub files: Vec<File>,
    pub items: Vec<Item>,
    pub links: Vec<Link>,
    /// In the order of their ids.
    pub bodies: Vec<(String, Vec<Step>)>,
}

#[derive(Serialize, Debug)]
pub struct File {
    pub path: String,
    pub language: String,
    pub parse_errors: u64,
}

#[derive(Serialize, Debug, Default)]
pub struct Item {
    pub id: String,
    pub kind: &'static str,
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub form: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub declared_in: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub namespace: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub visibility: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub r#type: Option<Type>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub r#virtual: Option<bool>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub r#abstract: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub r#static: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub params: Option<Vec<Param>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub returns: Option<Type>,
    pub at: Vec<Place>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub doc: Option<String>,
}

#[derive(Serialize, Debug)]
pub struct Type {
    pub text: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub item: Option<String>,
}

#[derive(Serialize, Debug)]
pub struct Param {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    pub r#type: Type,
}

#[derive(Serialize, Debug)]
pub struct Place {
    pub file: String,
    pub line: u64,
    pub end: u64,
    pub role: String,
}

#[derive(Serialize, Debug, Clone, PartialEq, Eq, Hash)]
pub struct Link {
    pub kind: String,
    pub from: String,
    pub to: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub text: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub via: Option<String>,
    #[serde(flatten)]
    pub sure: Sure,
}

/// How certain a link or call is.
#[derive(Serialize, Debug, Clone, PartialEq, Eq, Hash)]
pub struct Sure {
    pub certainty: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub why: Option<&'static str>,
}

#[derive(Serialize, Debug)]
#[serde(tag = "step", rename_all = "lowercase")]
pub enum Step {
    Call {
        line: u64,
        text: String,
        to: Vec<String>,
        #[serde(flatten)]
        sure: Sure,
    },
    If {
        line: u64,
        condition: String,
        then: Vec<Step>,
        #[serde(rename = "else", skip_serializing_if = "Vec::is_empty")]
        otherwise: Vec<Step>,
    },
    Loop {
        line: u64,
        text: String,
        body: Vec<Step>,
    },
    Switch {
        line: u64,
        on: String,
        cases: Vec<Branch>,
    },
    Try {
        line: u64,
        body: Vec<Step>,
        handlers: Vec<Branch>,
    },
    Closure {
        line: u64,
        text: String,
        body: Vec<Step>,
    },
    Return {
        line: u64,
        #[serde(skip_serializing_if = "Option::is_none")]
        text: Option<String>,
    },
}

#[derive(Serialize, Debug)]
pub struct Branch {
    pub label: String,
    pub body: Vec<Step>,
}

impl Graph {
    pub fn text(&self) -> String {
        let mut lines = vec![
            format!("  \"format\": {}", one_line(&self.format)),
            format!("  \"version\": {}", self.version),
            format!("  \"project\": {}", one_line(&self.project)),
        ];
        lines.extend(self.commit.iter().map(|commit| format!("  \"commit\": {}", one_line(commit))));
        lines.push(list("files", &self.files));
        lines.push(list("items", &self.items));
        lines.push(list("links", &self.links));
        let bodies = self.bodies.iter().map(|(id, steps)| format!("\n    {}: {}", one_line(id), one_line(steps)));
        lines.push(format!("  \"bodies\": {{{}\n  }}", bodies.collect::<Vec<_>>().join(",")));
        format!("{{\n{}\n}}\n", lines.join(",\n"))
    }
}

fn list<T: Serialize>(key: &str, entries: &[T]) -> String {
    let entries = entries.iter().map(|entry| format!("\n    {}", one_line(entry)));
    format!("  \"{key}\": [{}\n  ]", entries.collect::<Vec<_>>().join(","))
}

fn one_line<T: Serialize + ?Sized>(value: &T) -> String {
    let mut out = Vec::new();
    value.serialize(&mut Serializer::with_formatter(&mut out, Spaced)).expect("it's plain data");
    String::from_utf8(out).expect("JSON is UTF-8")
}

/// One line, with a space after each comma and colon.
struct Spaced;

impl Spaced {
    fn comma<W: ?Sized + Write>(out: &mut W, first: bool) -> io::Result<()> {
        if first { Ok(()) } else { out.write_all(b", ") }
    }
}

impl Formatter for Spaced {
    fn begin_array_value<W: ?Sized + Write>(&mut self, out: &mut W, first: bool) -> io::Result<()> {
        Self::comma(out, first)
    }

    fn begin_object_key<W: ?Sized + Write>(&mut self, out: &mut W, first: bool) -> io::Result<()> {
        Self::comma(out, first)
    }

    fn begin_object_value<W: ?Sized + Write>(&mut self, out: &mut W) -> io::Result<()> {
        out.write_all(b": ")
    }
}
