//! What a graph file has to look like, entry by entry. It accepts exactly what
//! `schema/graph.schema.json` does, and `tools/compare-check.py` compares the two.
//!
//! It keeps only what the rules in `core/` need, and skips fields it doesn't know.

use serde_json::{Map, Value};
use std::collections::HashSet;
use venation_core::graph::{Certainty, Kind, LinkKind};

pub struct File<'a> {
    pub paths: Vec<&'a str>,
    pub items: Vec<Item<'a>>,
    pub links: Vec<Link<'a>>,
    /// In the order of their ids.
    pub bodies: Vec<Body<'a>>,
}

pub struct Item<'a> {
    pub id: &'a str,
    pub kind: Kind,
    pub owner: Option<&'a str>,
    /// The project types that its own type, its parameters and its result name.
    pub types: Vec<&'a str>,
    pub files: Vec<&'a str>,
}

pub struct Link<'a> {
    pub kind: LinkKind,
    pub source: &'a str,
    pub target: Option<&'a str>,
    pub via: Option<&'a str>,
    pub certainty: Certainty,
    pub reason: bool,
}

pub struct Body<'a> {
    pub owner: &'a str,
    /// Every call in its steps, however deep, in order.
    pub calls: Vec<Call<'a>>,
}

pub struct Call<'a> {
    pub line: u64,
    pub text: &'a str,
    pub targets: Vec<&'a str>,
    pub certainty: Certainty,
    pub reason: bool,
}

/// Where the file has the wrong shape, and why.
#[derive(Debug)]
pub struct Misshapen {
    place: String,
    why: String,
}

impl Misshapen {
    fn within(mut self, outer: &str) -> Self {
        self.place.insert_str(0, outer);
        self
    }
}

impl From<Misshapen> for String {
    fn from(wrong: Misshapen) -> String {
        match wrong.place.trim_start_matches('.') {
            "" => wrong.why,
            place => format!("{place}: {}", wrong.why),
        }
    }
}

type Shape<T> = Result<T, Misshapen>;
type Object = Map<String, Value>;

fn wrong<T>(why: impl Into<String>) -> Shape<T> {
    Err(Misshapen { place: String::new(), why: why.into() })
}

/// The start of a value, for a message.
fn show(value: &Value) -> String {
    match value {
        Value::Array(_) => "a list".into(),
        Value::Object(_) => "an object".into(),
        _ => {
            let text = value.to_string();
            match text.char_indices().nth(80) {
                Some((end, _)) => format!("{}…", &text[..end]),
                None => text,
            }
        }
    }
}

// ---- Pieces ----

fn object(value: &Value) -> Shape<&Object> {
    value.as_object().map_or_else(|| wrong(format!("{} isn't an object", show(value))), Ok)
}

fn optional<'a, T>(
    from: &'a Object,
    key: &str,
    read: impl FnOnce(&'a Value) -> Shape<T>,
) -> Shape<Option<T>> {
    match from.get(key) {
        None => Ok(None),
        Some(value) => read(value).map(Some).map_err(|error| error.within(&format!(".{key}"))),
    }
}

fn required<'a, T>(
    from: &'a Object,
    key: &str,
    read: impl FnOnce(&'a Value) -> Shape<T>,
) -> Shape<T> {
    optional(from, key, read)?.map_or_else(|| wrong(format!("`{key}` is missing")), Ok)
}

fn list<'a, T>(value: &'a Value, mut read: impl FnMut(&'a Value) -> Shape<T>) -> Shape<Vec<T>> {
    let Some(entries) = value.as_array() else {
        return wrong(format!("{} isn't a list", show(value)));
    };
    let read = |(i, entry)| read(entry).map_err(|error| error.within(&format!("[{i}]")));
    entries.iter().enumerate().map(read).collect()
}

fn text(value: &Value) -> Shape<&str> {
    match value.as_str() {
        Some("") => wrong("it's empty"),
        Some(text) => Ok(text),
        None => wrong(format!("{} isn't text", show(value))),
    }
}

fn yes_or_no(value: &Value) -> Shape<bool> {
    value.as_bool().map_or_else(|| wrong(format!("{} isn't true or false", show(value))), Ok)
}

/// A whole number that isn't less than `least`. JSON Schema counts 2.0 as one too.
fn whole(value: &Value, least: u64) -> Shape<u64> {
    let number = value.as_u64().or_else(|| {
        value.as_f64().filter(|number| *number >= 0.0 && number.fract() == 0.0).map(|n| n as u64)
    });
    match number {
        Some(number) if number >= least => Ok(number),
        _ => wrong(format!("{} isn't a whole number from {least} up", show(value))),
    }
}

fn line(value: &Value) -> Shape<u64> {
    whole(value, 1)
}

fn one_of<'a>(value: &'a Value, words: &[&str]) -> Shape<&'a str> {
    match value.as_str() {
        Some(word) if words.contains(&word) => Ok(word),
        _ => wrong(format!("{} isn't one of: {}", show(value), words.join(", "))),
    }
}

/// Whether it's a language, a colon and a name.
fn is_id(text: &str) -> bool {
    text.split_once(':').is_some_and(|(language, name)| {
        !language.is_empty()
            && language.bytes().all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_'))
            && !name.is_empty()
            && !name.starts_with(['\n', '\r', '\u{2028}', '\u{2029}'])
    })
}

fn id(value: &Value) -> Shape<&str> {
    match value.as_str() {
        Some(id) if is_id(id) => Ok(id),
        _ => wrong(format!("{} isn't an id", show(value))),
    }
}

/// A path that stays inside the scanned folder.
fn path(value: &Value) -> Shape<&str> {
    let path = text(value)?;
    if path.starts_with('/') || path.split('/').any(|part| part == "..") {
        return wrong(format!("{} isn't a path inside the scanned folder", show(value)));
    }
    Ok(path)
}

fn visibility(value: &Value) -> Shape<&str> {
    one_of(value, &["public", "protected", "private"])
}

fn certainty(value: &Value) -> Shape<Certainty> {
    Ok(match one_of(value, &["certain", "guessed", "unknown"])? {
        "certain" => Certainty::Certain,
        "guessed" => Certainty::Guessed,
        _ => Certainty::Unknown,
    })
}

// ---- Entries ----

/// The older format is canopy's name for the same thing, and differs only in its reasons.
#[derive(Clone, Copy)]
struct Reader {
    older: bool,
}

pub fn read(value: &Value) -> Shape<File<'_>> {
    let file = object(value)?;
    let older = required(file, "format", |v| one_of(v, &["venation", "canopy-graph"]))?;
    required(file, "version", |v| match v.as_f64() {
        Some(1.0) => Ok(()),
        Some(newer) if newer > 1.0 => {
            wrong(format!("version {v} is newer than this program can read"))
        }
        _ => wrong(format!("there's no version {}", show(v))),
    })?;
    let reader = Reader { older: older == "canopy-graph" };
    required(file, "project", text)?;
    optional(file, "commit", text)?;
    Ok(File {
        paths: required(file, "files", |v| list(v, listed_file))?,
        items: required(file, "items", |v| list(v, item))?,
        links: required(file, "links", |v| list(v, |v| reader.link(v)))?,
        bodies: required(file, "bodies", |v| reader.bodies(v))?,
    })
}

fn listed_file(value: &Value) -> Shape<&str> {
    let file = object(value)?;
    required(file, "language", text)?;
    required(file, "parse_errors", |v| whole(v, 0))?;
    required(file, "path", path)
}

/// Gives the file it's in.
fn place(value: &Value) -> Shape<&str> {
    let place = object(value)?;
    required(place, "line", line)?;
    optional(place, "end", line)?;
    required(place, "role", |v| one_of(v, &["declaration", "definition"]))?;
    required(place, "file", path)
}

/// Gives the project type it leads to, if there is one.
fn type_of(value: &Value) -> Shape<Option<&str>> {
    let found = object(value)?;
    required(found, "text", text)?;
    optional(found, "item", id)
}

fn param(value: &Value) -> Shape<Option<&str>> {
    let param = object(value)?;
    optional(param, "name", text)?;
    required(param, "type", type_of)
}

fn item(value: &Value) -> Shape<Item<'_>> {
    let item = object(value)?;
    let id = required(item, "id", id)?;
    let read = || {
        let kind = required(item, "kind", |v| one_of(v, &["class", "field", "method", "function"]))?;
        let needs: &[&str] = match kind {
            "class" => &[],
            "field" => &["owner", "visibility"],
            "method" => &["owner", "visibility", "virtual", "params"],
            _ => &["params"],
        };
        if let Some(key) = needs.iter().find(|key| !item.contains_key(**key)) {
            return wrong(format!("a {kind} needs `{key}`"));
        }
        if kind == "function" && item.contains_key("owner") {
            return wrong("a function has no `owner`. In a class, it's a method");
        }
        for key in ["name", "namespace", "form"] {
            optional(item, key, text)?;
        }
        required(item, "name", text)?;
        optional(item, "visibility", visibility)?;
        for key in ["virtual", "abstract", "static"] {
            optional(item, key, yes_or_no)?;
        }
        let files = required(item, "at", |v| list(v, place))?;
        if files.is_empty() {
            return wrong("`at` is empty");
        }
        let mut types = optional(item, "params", |v| list(v, param))?.unwrap_or_default();
        types.push(optional(item, "type", type_of)?.flatten());
        types.push(optional(item, "returns", type_of)?.flatten());
        Ok(Item {
            id,
            kind: match kind {
                "class" => Kind::Class,
                "field" => Kind::Field,
                "method" => Kind::Method,
                _ => Kind::Function,
            },
            owner: optional(item, "owner", self::id)?,
            types: types.into_iter().flatten().collect(),
            files,
        })
    };
    read().map_err(|error| error.within(&format!(" ({id})")))
}

impl Reader {
    /// Whether there's a reason. In the older format it's any text.
    fn reason(self, from: &Object) -> Shape<bool> {
        let read = |value| match self.older {
            true => text(value),
            false => one_of(value, &["virtual", "several", "ending", "generic"]),
        };
        Ok(optional(from, "why", read)?.is_some())
    }

    fn link(self, value: &Value) -> Shape<Link<'_>> {
        let link = object(value)?;
        let target = required(link, "to", |v| if v.is_null() { Ok(None) } else { id(v).map(Some) })?;
        if optional(link, "text", text)?.is_none() && target.is_none() {
            return wrong("`text` is missing, and `to` is null");
        }
        Ok(Link {
            kind: required(link, "kind", |v| {
                Ok(match one_of(v, &["inherits", "implements", "uses"])? {
                    "inherits" => LinkKind::Inherits,
                    "implements" => LinkKind::Implements,
                    _ => LinkKind::Uses,
                })
            })?,
            source: required(link, "from", id)?,
            target,
            via: optional(link, "via", id)?,
            certainty: required(link, "certainty", certainty)?,
            reason: self.reason(link)?,
        })
    }

    fn bodies(self, value: &Value) -> Shape<Vec<Body<'_>>> {
        let mut bodies = Vec::new();
        for (owner, value) in object(value)? {
            let mut calls = Vec::new();
            let read = match is_id(owner) {
                true => self.steps(value, &mut calls),
                false => wrong("that isn't an id"),
            };
            read.map_err(|error| error.within(&format!("[{owner:?}]")))?;
            bodies.push(Body { owner, calls });
        }
        bodies.sort_by_key(|body| body.owner);
        Ok(bodies)
    }

    /// Adds the calls in some steps to `calls`.
    fn steps<'a>(self, value: &'a Value, calls: &mut Vec<Call<'a>>) -> Shape<()> {
        list(value, |step| self.step(step, calls))?;
        Ok(())
    }

    fn branches<'a>(self, value: &'a Value, calls: &mut Vec<Call<'a>>) -> Shape<()> {
        list(value, |branch| {
            let branch = object(branch)?;
            required(branch, "label", text)?;
            required(branch, "body", |v| self.steps(v, calls))
        })?;
        Ok(())
    }

    fn step<'a>(self, value: &'a Value, calls: &mut Vec<Call<'a>>) -> Shape<()> {
        const STEPS: [&str; 7] = ["call", "if", "loop", "closure", "switch", "try", "return"];
        let step = object(value)?;
        let line = required(step, "line", line)?;
        match required(step, "step", |v| one_of(v, &STEPS))? {
            "call" => {
                let targets = required(step, "to", |v| {
                    let ids = list(v, id)?;
                    let mut seen = HashSet::new();
                    match ids.iter().find(|id| !seen.insert(**id)) {
                        Some(twice) => wrong(format!("{twice} is there twice")),
                        None => Ok(ids),
                    }
                })?;
                calls.push(Call {
                    line,
                    text: required(step, "text", text)?,
                    targets,
                    certainty: required(step, "certainty", certainty)?,
                    reason: self.reason(step)?,
                });
            }
            "if" => {
                required(step, "condition", text)?;
                required(step, "then", |v| self.steps(v, calls))?;
                optional(step, "else", |v| self.steps(v, calls))?;
            }
            "switch" => {
                required(step, "on", text)?;
                required(step, "cases", |v| self.branches(v, calls))?;
            }
            "try" => {
                required(step, "body", |v| self.steps(v, calls))?;
                required(step, "handlers", |v| self.branches(v, calls))?;
            }
            "return" => {
                optional(step, "text", text)?;
            }
            _ => {
                required(step, "text", text)?;
                required(step, "body", |v| self.steps(v, calls))?;
            }
        }
        Ok(())
    }
}
