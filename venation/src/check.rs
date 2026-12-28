//! `venation check`: whether a graph file is valid, and if not, which rule it breaks and where.

use crate::file::{self, File};
use crate::json;
use std::collections::BTreeSet;
use venation_core::graph::{self, Graph, Id, LinkKind, Problem, Rule, Spot};

/// A file that has the right shape.
pub struct Answer {
    pub items: usize,
    pub links: usize,
    pub bodies: usize,
    pub broken: Option<Broken>,
}

pub struct Broken {
    /// Counts the items and bodies in the order of their ids.
    pub problem: Problem,
    /// The same place, for a person.
    pub place: String,
}

/// Checks a graph file. The error says why it couldn't be read.
pub fn check(text: &[u8]) -> Result<Answer, String> {
    json::with_parsed(text, |value| check_file(file::read(value)?))
}

fn check_file(mut file: File) -> Result<Answer, String> {
    // The core wants them in order, and reports the second of two with the same id.
    file.items.sort_by_key(|item| item.id);
    let broken = graph::check(&in_numbers(&file)?).map(|problem| Broken {
        place: describe(&file, &problem.spot),
        problem,
    });
    Ok(Answer {
        items: file.items.len(),
        links: file.links.len(),
        bodies: file.bodies.len(),
        broken,
    })
}

/// The same graph, with each name replaced by its position in one sorted list of them all.
fn in_numbers(file: &File) -> Result<Graph, String> {
    let mut names: BTreeSet<&str> = file.paths.iter().copied().collect();
    for item in &file.items {
        names.insert(item.id);
        names.extend(item.declared_in);
        names.extend(&item.types);
        names.extend(&item.files);
    }
    for link in &file.links {
        names.insert(link.source);
        names.extend(link.target);
        names.extend(link.via);
    }
    for body in &file.bodies {
        names.insert(body.owner);
        names.extend(body.calls.iter().flat_map(|call| &call.targets));
    }
    let names: Vec<&str> = names.into_iter().collect();
    if Id::try_from(names.len()).is_err() {
        return Err("it has too many names".into());
    }
    let number = |name: &str| names.binary_search(&name).expect("every name is listed") as Id;
    let numbers = |list: &Vec<&str>| list.iter().map(|name| number(name)).collect();

    let call = |call: &file::Call| graph::Call {
        targets: numbers(&call.targets),
        certainty: call.certainty,
        reason: call.reason,
    };
    Ok(Graph {
        files: numbers(&file.paths),
        items: file
            .items
            .iter()
            .map(|item| graph::Item {
                id: number(item.id),
                kind: item.kind,
                owner: item.declared_in.map(number),
                types: numbers(&item.types),
                files: numbers(&item.files),
            })
            .collect(),
        links: file
            .links
            .iter()
            .map(|link| graph::Link {
                kind: link.kind,
                source: number(link.source),
                target: link.target.map(number),
                via: link.via.map(number),
                certainty: link.certainty,
                reason: link.reason,
            })
            .collect(),
        bodies: file
            .bodies
            .iter()
            .map(|body| graph::Body {
                owner: number(body.owner),
                calls: body.calls.iter().map(call).collect(),
            })
            .collect(),
    })
}

fn describe(file: &File, spot: &Spot) -> String {
    match *spot {
        Spot::Item(i) => format!("item {}", file.items[i].id),
        Spot::Link(i) => {
            let link = &file.links[i];
            let verb = match link.kind {
                LinkKind::Inherits => "inherits",
                LinkKind::Implements => "implements",
                LinkKind::Uses => "uses",
            };
            let target = link.target.unwrap_or("something outside the project");
            let via = link.via.map(|via| format!(" via {via}")).unwrap_or_default();
            format!("links[{i}], {} {verb} {target}{via}", link.source)
        }
        Spot::Body(i) => format!("the body of {}", file.bodies[i].owner),
        Spot::Call(body, i) => {
            let body = &file.bodies[body];
            let call = &body.calls[i];
            format!("the call {:?} on line {}, in {}", call.text, call.line, body.owner)
        }
    }
}

/// A rule's name in `FORMAT.md`.
pub fn code(rule: &Rule) -> &'static str {
    match rule {
        Rule::RepeatedId => "repeated_id",
        Rule::OwnerNotAClass => "declared_in_not_a_class",
        Rule::OwnerIsItself => "declared_in_itself",
        Rule::TypeNotAClass => "type_not_a_class",
        Rule::FileNotListed => "file_not_listed",
        Rule::SourceWrong => "source_wrong",
        Rule::TargetNotAClass => "target_not_a_class",
        Rule::ViaNotAField => "via_not_a_field",
        Rule::ViaOfAnotherClass => "via_of_another_class",
        Rule::BodyWithoutFunction => "body_without_function",
        Rule::CallTargetWrong => "call_target_wrong",
        Rule::CertainNotOne => "certain_not_one",
        Rule::GuessedWithoutTarget => "guessed_without_target",
        Rule::GuessedWithoutReason => "guessed_without_reason",
        Rule::UnknownWithTarget => "unknown_with_target",
    }
}

/// What's wrong when a rule is broken.
pub fn meaning(rule: &Rule) -> &'static str {
    match rule {
        Rule::RepeatedId => "two items have this id",
        Rule::OwnerNotAClass => "its `declared_in` isn't a class in the file",
        Rule::OwnerIsItself => "it's declared in itself",
        Rule::TypeNotAClass => "one of its types has an `item` that isn't a class in the file",
        Rule::FileNotListed => "it's in a file that `files` doesn't list",
        Rule::SourceWrong => "its `from` isn't in the file, or can't start this kind of link",
        Rule::TargetNotAClass => "its `to` isn't a class in the file",
        Rule::ViaNotAField => "its `via` isn't a field in the file",
        Rule::ViaOfAnotherClass => "its `via` is a field of a class other than its `from`",
        Rule::BodyWithoutFunction => "that isn't a function or method in the file",
        Rule::CallTargetWrong => "its `to` lists something that isn't a function or method in the file",
        Rule::CertainNotOne => "it's certain, but doesn't have exactly one target",
        Rule::GuessedWithoutTarget => "it's guessed, but has no target",
        Rule::GuessedWithoutReason => "it's guessed, but has no `why`",
        Rule::UnknownWithTarget => "it's unknown, but has a target",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A graph with one function, and these steps in it.
    fn with_steps(steps: &str) -> String {
        format!(
            r#"{{"format": "venation", "version": 1, "project": "p", "links": [],
                "files": [{{"path": "a.py", "language": "python", "parse_errors": 0}}],
                "items": [{{"id": "python:f()", "kind": "function", "name": "f", "params": [],
                            "at": [{{"file": "a.py", "line": 1, "role": "definition"}}]}}],
                "bodies": {{"python:f()": {steps}}}}}"#
        )
    }

    #[test]
    fn finds_a_problem_however_deep() {
        let levels = 4_000;
        let bad = r#"[{"step": "call", "line": 7, "text": "g()", "to": [], "certainty": "certain"}]"#;
        let open = r#"[{"step": "loop", "line": 2, "text": "while", "body": "#;
        let steps = open.repeat(levels) + bad + &"}]".repeat(levels);
        let broken = check(with_steps(&steps).as_bytes()).unwrap().broken.unwrap();
        assert_eq!(code(&broken.problem.rule), "certain_not_one");
        assert_eq!(broken.place, "the call \"g()\" on line 7, in python:f()");
    }

    #[test]
    fn says_where_the_shape_is_wrong() {
        let step = r#"[{"step": "if", "line": 2, "condition": "c", "then": [{"step": "return"}]}]"#;
        let Err(why) = check(with_steps(step).as_bytes()) else { panic!("it was read") };
        assert_eq!(why, "bodies[\"python:f()\"][0].then[0]: `line` is missing");
    }

    #[test]
    fn refuses_two_bodies_with_one_id() {
        let twice = with_steps(r#"[], "python:f()": []"#);
        let Err(why) = check(twice.as_bytes()) else { panic!("it was read") };
        assert!(why.contains("is there twice"), "{why}");
    }
}
