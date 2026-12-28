//! Answers written by hand. A body is written one step per line, and what's inside a step has two
//! more spaces. `-> f, g` after a call is what it reaches. In an answer the first character is the
//! change: `+` added, `-` removed, `>` moved in, `<` moved out, `~` changed.

use super::diff;
use serde_json::{json, Value};

/// Some functions, all with the ids that the notes name.
fn graph(bodies: &[(&str, &str)]) -> Value {
    let name = |id: &str| id.rsplit("::").next().unwrap().split('(').next().unwrap().to_string();
    let names = ["f()", "g()", "h()", "main()"].iter().chain(bodies.iter().map(|(id, _)| id)).copied();
    let mut names: Vec<&str> = names.collect();
    names.sort();
    names.dedup();
    let item = |id: &&str| json!({"id": format!("cpp:{id}"), "kind": "function", "name": name(id), "params": [], "at": [at("a.cpp", 1)]});
    let bodies = bodies.iter().map(|(id, notes)| (format!("cpp:{id}"), steps(notes))).collect::<serde_json::Map<_, _>>();
    json!({
        "format": "venation", "version": 1, "project": "test",
        "files": [{"path": "a.cpp", "language": "cpp", "parse_errors": 0}, {"path": "b.cpp", "language": "cpp", "parse_errors": 0}],
        "items": names.iter().map(item).collect::<Vec<_>>(), "links": [], "bodies": bodies,
    })
}

fn at(file: &str, line: u64) -> Value {
    json!({"file": file, "line": line, "end": line, "role": "definition"})
}

/// Reads the notes. Every step has another line number.
fn steps(notes: &str) -> Value {
    let lines: Vec<&str> = notes.lines().filter(|line| !line.trim().is_empty()).collect();
    let edge = lines.first().map_or(0, |line| line.len() - line.trim_start().len());
    let mut line = 0;
    let (found, rest) = block(&lines, edge, &mut line);
    assert!(rest.is_empty(), "{rest:?}");
    found
}

fn block<'a>(mut lines: &'a [&'a str], depth: usize, number: &mut u64) -> (Value, &'a [&'a str]) {
    let mut out: Vec<Value> = vec![];
    while let Some(first) = lines.first() {
        if first.len() - first.trim_start().len() < depth {
            break;
        }
        *number += 1;
        let (word, words) = first.trim().split_once(' ').unwrap_or((first.trim(), ""));
        lines = &lines[1..];
        if word == "call" {
            let (text, to) = words.split_once(" -> ").unwrap_or((words, ""));
            let to: Vec<String> = to.split(", ").filter(|id| !id.is_empty()).map(|id| format!("cpp:{id}")).collect();
            let certainty = ["unknown", "certain", "guessed"][to.len().min(2)];
            let mut step = json!({"step": "call", "line": number, "text": text, "to": to, "certainty": certainty});
            if to.len() > 1 {
                step["why"] = "several".into();
            }
            out.push(step);
            continue;
        }
        if word == "return" {
            let mut step = json!({"step": "return", "line": number});
            if !words.is_empty() {
                step["text"] = words.into();
            }
            out.push(step);
            continue;
        }
        let (body, rest) = block(lines, depth + 2, number);
        lines = rest;
        let line = *number;
        match word {
            "if" => out.push(json!({"step": "if", "line": line, "condition": words, "then": body})),
            "else" => out.last_mut().unwrap()["else"] = body,
            "loop" | "closure" => out.push(json!({"step": word, "line": line, "text": words, "body": body})),
            "switch" => out.push(json!({"step": "switch", "line": line, "on": words, "cases": []})),
            "try" => out.push(json!({"step": "try", "line": line, "body": body, "handlers": []})),
            "case" | "catch" => {
                let field = if word == "case" { "cases" } else { "handlers" };
                let case = json!({"label": words, "body": body});
                out.last_mut().unwrap()[field].as_array_mut().unwrap().push(case);
            }
            _ => panic!("{word}"),
        }
    }
    (out.into(), lines)
}

fn compare(old: &Value, new: &Value, renames: &[(&str, &str)]) -> Value {
    let renames: Vec<_> = renames.iter().map(|(old, new)| (old.to_string(), new.to_string())).collect();
    serde_json::from_str(&diff(old.to_string().as_bytes(), new.to_string().as_bytes(), &renames).unwrap()).unwrap()
}

/// The merged steps in the same notation.
fn notes(steps: &Value, depth: usize, out: &mut String) {
    let sign = |entry: &Value| match entry["change"].as_str() {
        None => ' ',
        Some("added") => '+',
        Some("removed") => '-',
        Some("moved_in") => '>',
        Some("moved_out") => '<',
        Some("changed") => '~',
        Some(other) => panic!("{other}"),
    };
    for step in steps.as_array().unwrap() {
        let kind = step["step"].as_str().unwrap();
        let words = ["text", "condition", "on"].iter().find_map(|field| step[field].as_str()).unwrap_or_default();
        let was = ["text", "condition", "on"].iter().find_map(|field| step["was"][field].as_str());
        let targets = |of: &Value| {
            let to: Vec<_> = of["to"].as_array().into_iter().flatten().map(|id| id.as_str().unwrap().trim_start_matches("cpp:")).collect();
            if to.is_empty() { String::new() } else { format!(" -> {}", to.join(", ")) }
        };
        let mut line = format!("{} {}{kind} {words}{}", sign(step), "  ".repeat(depth), targets(step));
        if let Some(was) = was {
            line += &format!(" (was {was})");
        }
        if step["was"].get("to").is_some() {
            line += &format!(" (went{})", targets(&step["was"]));
        }
        out.push_str(line.trim_end());
        out.push('\n');
        for field in ["then", "body"] {
            if step.get(field).is_some() {
                notes(&step[field], depth + 1, out);
            }
        }
        if step.get("else").is_some() {
            out.push_str(&format!("  {}else\n", "  ".repeat(depth)));
            notes(&step["else"], depth + 1, out);
        }
        for (field, word) in [("cases", "case"), ("handlers", "catch")] {
            for case in step[field].as_array().into_iter().flatten() {
                let was = case["was"]["label"].as_str().map_or(String::new(), |was| format!(" (was {was})"));
                out.push_str(&format!("{} {}{word} {}{was}\n", sign(case), "  ".repeat(depth), case["label"].as_str().unwrap()));
                notes(&case["body"], depth + 1, out);
            }
        }
    }
}

#[track_caller]
fn body_changes(old: &str, new: &str, change: Option<&str>, expected: &str) {
    let merged = compare(&graph(&[("main()", old)]), &graph(&[("main()", new)]), &[]);
    let mut found = String::new();
    notes(&merged["bodies"]["cpp:main()"], 0, &mut found);
    let tidy = |notes: &str| notes.lines().filter_map(|line| line.trim_end().strip_prefix("        ")).fold(String::new(), |all, line| all + line + "\n");
    assert_eq!(found, tidy(expected));
    let main = merged["items"].as_array().unwrap().iter().find(|item| item["id"] == "cpp:main()").unwrap();
    assert_eq!(main["what"][0].as_str(), change);
}

#[test]
fn the_same_steps_on_other_lines_are_no_change() {
    let body = "call f() -> f()\nif x\n  call g() -> g()\nelse\n  return 1";
    let (old, mut new) = (graph(&[("main()", body)]), graph(&[("main()", body)]));
    new["bodies"]["cpp:main()"][0]["line"] = 90.into();
    new["items"][3]["at"][0]["line"] = 80.into();
    new["items"][3]["at"][0]["end"] = 99.into();
    let merged = compare(&old, &new, &[]);
    assert!(!merged.to_string().contains("\"change\""));
    assert_eq!(merged["bodies"]["cpp:main()"][0]["line"], 90);
}

#[test]
fn calls_come_and_go() {
    body_changes("call a()\ncall b()\ncall c()", "call a()\ncall x()\ncall c()\ncall d()", Some("body"), "
          call a()
        - call b()
        + call x()
          call c()
        + call d()
        ");
}

#[test]
fn a_call_with_other_arguments_is_the_same_call() {
    body_changes("call a(1)\ncall b()", "call b()\ncall a(2, c())", Some("body"), "
        - call a(1)
          call b()
        + call a(2, c())
        ");
    body_changes("call a(1)\ncall b()", "call a(2, c())\ncall b()", Some("body"), "
        ~ call a(2, c()) (was a(1))
          call b()
        ");
    // Another object is another call
    body_changes("call a.on()", "call b.on()", Some("body"), "
        - call a.on()
        + call b.on()
        ");
}

#[test]
fn a_call_that_goes_elsewhere_is_told_apart() {
    body_changes("call run() -> f()", "call run() -> g()", Some("targets"), "
        ~ call run() -> g() (went -> f())
        ");
    body_changes("call run() -> f()", "call run() -> f(), g()", Some("targets"), "
        ~ call run() -> f(), g() (went -> f())
        ");
    body_changes("call run() -> f()", "call run()", Some("targets"), "
        ~ call run() (went -> f())
        ");
}

#[test]
fn a_changed_step_says_where_it_was() {
    let merged = compare(&graph(&[("main()", "call a(1)")]), &graph(&[("main()", "call b()\ncall a(2)")]), &[]);
    let step = &merged["bodies"]["cpp:main()"][1];
    assert_eq!((&step["line"], &step["was"]), (&json!(2), &json!({"text": "a(1)", "line": 1})));
}

#[test]
fn moves_are_not_a_loss() {
    body_changes("call a()\ncall b()\ncall c()", "call b()\ncall c()\ncall a()", Some("body"), "
        < call a()
          call b()
          call c()
        > call a()
        ");
    // Into a branch
    body_changes("call a()\ncall b()", "call a()\nif x\n  call b()", Some("body"), "
          call a()
        < call b()
        + if x
        >   call b()
        ");
    // With all that's in it
    body_changes("loop l\n  call a()\n  call b()\ncall c()\ncall d()\ncall e()", "call c()\ncall d()\ncall e()\nloop l\n  call a()\n  call b()", Some("body"), "
        < loop l
        <   call a()
        <   call b()
          call c()
          call d()
          call e()
        > loop l
        >   call a()
        >   call b()
        ");
    // Not if it goes somewhere else now, and one return is like another
    body_changes("call a() -> f()\ncall b()\ncall c()\nreturn", "return\ncall b()\ncall c()\ncall a() -> g()", Some("body"), "
        - call a() -> f()
        + return
          call b()
          call c()
        - return
        + call a() -> g()
        ");
    // The loop takes its own call along, so the first one is gone
    body_changes("call a()\nloop l\n  call a()\ncall c()\ncall d()\ncall e()", "call c()\ncall d()\ncall e()\nloop l\n  call a()", Some("body"), "
        - call a()
        < loop l
        <   call a()
          call c()
          call d()
          call e()
        > loop l
        >   call a()
        ");
    // Each one only once
    body_changes("call a()\ncall b()\ncall c()", "call b()\ncall c()\ncall a()\ncall a()", Some("body"), "
        < call a()
          call b()
          call c()
        > call a()
        + call a()
        ");
}

#[test]
fn branches_keep_their_place() {
    body_changes("if x\n  call a()\n  call b()\nelse\n  call c()", "if y\n  call a()\n  call b()\nelse\n  call d()", Some("body"), "
        ~ if y (was x)
            call a()
            call b()
          else
        -   call c()
        +   call d()
        ");
    body_changes("if x\n  call a()", "if x\n  call a()\nelse\n  call b()", Some("body"), "
          if x
            call a()
          else
        +   call b()
        ");
    // Nothing in common
    body_changes("if x\n  call a()", "if y\n  call b()", Some("body"), "
        - if x
        -   call a()
        + if y
        +   call b()
        ");
    body_changes("loop x\n  call a()", "if x\n  call a()", Some("body"), "
        - loop x
        <   call a()
        + if x
        >   call a()
        ");
}

#[test]
fn cases_and_handlers() {
    body_changes(
        "switch k\ncase A\n  call a()\ncase B\n  call b()\ncase C\n  call c()",
        "switch k\ncase A\n  call a()\ncase C | D\n  call c()\ncase E\n  call e()",
        Some("body"),
        "
          switch k
          case A
            call a()
        - case B
        -   call b()
        ~ case C | D (was C)
            call c()
        + case E
        +   call e()
        ",
    );
    body_changes("try\n  call a()\ncatch X\n  call b()", "try\n  call a()\ncatch X\n  call c()\ncatch Y", Some("body"), "
          try
            call a()
          catch X
        -   call b()
        +   call c()
        + catch Y
        ");
}

#[test]
fn a_body_that_is_all_new() {
    body_changes("", "loop l\n  call a()", Some("body"), "
        + loop l
        +   call a()
        ");
}

// ---- Items, links and renames ----

/// A class with a field, a method and a constructor, and one that uses it.
fn classes(name: &str, file: &str) -> Value {
    let id = format!("cpp:app::{name}");
    json!({
        "format": "venation", "version": 1, "project": "test",
        "files": [{"path": file, "language": "cpp", "parse_errors": 0}],
        "items": [
            {"id": id, "kind": "class", "name": name, "form": "class", "namespace": "app", "at": [at(file, 1)]},
            {"id": format!("{id}::pin"), "kind": "field", "name": "pin", "declared_in": id, "visibility": "private",
             "type": {"text": "int"}, "at": [at(file, 2)]},
            {"id": format!("{id}::{name}(int)"), "kind": "method", "name": name, "declared_in": id, "visibility": "public",
             "virtual": false, "params": [{"name": "pin", "type": {"text": "int"}}], "at": [at(file, 3)]},
            {"id": format!("{id}::on()"), "kind": "method", "name": "on", "declared_in": id, "visibility": "public",
             "virtual": false, "params": [], "doc": "Turns it on.", "at": [at(file, 4)]},
            {"id": "cpp:User", "kind": "class", "name": "User", "form": "class", "at": [at(file, 8)]},
            {"id": "cpp:User::heater", "kind": "field", "name": "heater", "declared_in": "cpp:User", "visibility": "private",
             "type": {"text": format!("{name}&"), "item": id}, "at": [at(file, 9)]},
            {"id": format!("cpp:User::User({name}&)"), "kind": "method", "name": "User", "declared_in": "cpp:User", "visibility": "public",
             "virtual": false, "params": [{"name": "h", "type": {"text": format!("{name}&"), "item": id}}], "at": [at(file, 10)]},
            {"id": "cpp:User::go()", "kind": "method", "name": "go", "declared_in": "cpp:User", "visibility": "public",
             "virtual": false, "params": [], "at": [at(file, 11)]},
        ],
        "links": [{"kind": "uses", "from": "cpp:User", "to": id, "via": "cpp:User::heater", "certainty": "certain"}],
        "bodies": {
            format!("{id}::on()"): steps("call set(1)"),
            "cpp:User::go()": [
                {"step": "call", "line": 11, "text": "heater.on()", "to": [format!("{id}::on()")], "certainty": "certain"},
                {"step": "call", "line": 12, "text": format!("{name}::log(\"Relays\")"), "to": [], "certainty": "unknown"},
            ],
        },
    })
}

/// `change id what` of all that isn't the same.
fn listed(merged: &Value, list: &str) -> Vec<String> {
    let changed = merged[list].as_array().unwrap().iter().filter(|entry| entry.get("change").is_some());
    changed
        .map(|entry| {
            let what: Vec<_> = entry["what"].as_array().into_iter().flatten().map(|what| what.as_str().unwrap()).collect();
            let name = entry["id"].as_str().map_or_else(|| format!("{} {} {}", entry["kind"], entry["from"], entry["to"]).replace('"', ""), String::from);
            format!("{} {name} {}", entry["change"].as_str().unwrap(), what.join(" ")).trim_end().to_string()
        })
        .collect()
}

#[test]
fn each_property_of_an_item_counts() {
    let old = classes("Relay", "a.h");
    for (item, field, value, expected) in [
        (0, "form", json!("struct"), "changed cpp:app::Relay form"),
        (1, "visibility", json!("public"), "changed cpp:app::Relay::pin visibility"),
        (1, "type", json!({"text": "long"}), "changed cpp:app::Relay::pin type"),
        (2, "params", json!([{"name": "p", "type": {"text": "int"}}]), "changed cpp:app::Relay::Relay(int) params"),
        (3, "virtual", json!(true), "changed cpp:app::Relay::on() virtual"),
        (3, "static", json!(true), "changed cpp:app::Relay::on() static"),
        (3, "abstract", json!(true), "changed cpp:app::Relay::on() abstract"),
        (3, "returns", json!({"text": "bool"}), "changed cpp:app::Relay::on() returns"),
        (3, "doc", json!("Turns the relay on."), "doc cpp:app::Relay::on() doc"),
        (0, "doc", json!("A relay."), "doc cpp:app::Relay doc"),
    ] {
        let mut new = old.clone();
        new["items"][item][field] = value;
        let merged = compare(&old, &new, &[]);
        assert_eq!(listed(&merged, "items"), [expected]);
        let was = &merged["items"][item]["was"];
        assert_eq!(was[field], old["items"][item][field], "the old value of {field}");
        assert_eq!(was["at"], old["items"][item]["at"]);
    }
    // A comment together with something else is more than a comment
    let mut new = old.clone();
    new["items"][3]["doc"] = "Other".into();
    new["items"][3]["virtual"] = true.into();
    assert_eq!(listed(&compare(&old, &new, &[]), "items"), ["changed cpp:app::Relay::on() doc virtual"]);
}

#[test]
fn a_file_that_moves_takes_its_members_along() {
    let (old, new) = (classes("Relay", "a.h"), classes("Relay", "in/a.h"));
    let merged = compare(&old, &new, &[]);
    assert_eq!(listed(&merged, "items"), ["changed cpp:app::Relay at", "changed cpp:User at"]);
    assert_eq!(merged["items"][3]["was"]["at"][0]["file"], "a.h", "a member that went along still says from where");
    // Only one member moves, and the file stays
    let mut new = old.clone();
    new["files"] = json!([{"path": "a.h", "language": "cpp", "parse_errors": 0}, {"path": "a.cpp", "language": "cpp", "parse_errors": 0}]);
    new["items"][3]["at"] = json!([at("a.cpp", 1)]);
    assert_eq!(listed(&compare(&old, &new, &[]), "items"), ["changed cpp:app::Relay::on() at"]);
}

#[test]
fn links_come_go_and_get_less_certain() {
    let old = classes("Relay", "a.h");
    let mut new = old.clone();
    new["links"][0]["certainty"] = "guessed".into();
    new["links"][0]["why"] = "ending".into();
    let merged = compare(&old, &new, &[]);
    assert_eq!(listed(&merged, "links"), ["changed uses cpp:User cpp:app::Relay"]);
    assert_eq!(merged["links"][0]["was"], json!({"certainty": "certain", "why": null}));
    new["links"] = json!([{"kind": "inherits", "from": "cpp:User", "to": "cpp:app::Relay", "certainty": "certain"}]);
    let found = listed(&compare(&old, &new, &[]), "links");
    assert_eq!(found, ["added inherits cpp:User cpp:app::Relay", "removed uses cpp:User cpp:app::Relay"]);
}

#[test]
fn what_is_gone_stands_where_it_was() {
    let old = classes("Relay", "a.h");
    let mut new = old.clone();
    new["items"].as_array_mut().unwrap().remove(1);
    let merged = compare(&old, &new, &[]);
    assert_eq!(merged["items"][1]["id"], "cpp:app::Relay::pin");
    assert_eq!(listed(&merged, "items"), ["removed cpp:app::Relay::pin"]);
}

#[test]
fn a_rename_is_suggested_and_then_accepted() {
    let (old, new) = (classes("Relay", "a.h"), classes("Solid", "a.h"));
    let merged = compare(&old, &new, &[]);
    assert_eq!(merged["suggestions"][0], json!({"from": "cpp:app::Relay", "to": "cpp:app::Solid", "because": "members", "shared": 3, "of": 3}));
    let found = listed(&merged, "items");
    assert!(found.contains(&"removed cpp:app::Relay".to_string()) && found.contains(&"added cpp:app::Solid".to_string()), "{found:?}");

    // All else that has the name in it isn't a change of its own
    let merged = compare(&old, &new, &[("cpp:app::Relay", "cpp:app::Solid")]);
    assert_eq!(listed(&merged, "items"), ["changed cpp:app::Solid name"]);
    assert_eq!(listed(&merged, "links"), [""; 0]);
    assert!(!merged["bodies"].to_string().contains("change"));
    assert_eq!(merged["suggestions"], json!([]));
    assert_eq!(merged["items"][3]["was"], json!({"id": "cpp:app::Relay::on()"}));
    assert_eq!(merged["items"][6]["was"], json!({"id": "cpp:User::User(Relay&)"}));
    assert_eq!(merged["items"].as_array().unwrap().len(), 8);
}

#[test]
fn a_member_that_goes_with_a_rename_still_shows() {
    let (old, mut new) = (classes("Relay", "a.h"), classes("Solid", "a.h"));
    new["items"].as_array_mut().unwrap().remove(1);
    let merged = compare(&old, &new, &[("cpp:app::Relay", "cpp:app::Solid")]);
    assert_eq!(listed(&merged, "items"), ["changed cpp:app::Solid name", "removed cpp:app::Relay::pin"]);
    assert_eq!(merged["items"][1]["declared_in"], "cpp:app::Solid");
}

#[test]
fn a_name_that_stays_in_a_text_is_no_change() {
    let (old, mut new) = (classes("Relay", "a.h"), classes("Solid", "a.h"));
    new["bodies"]["cpp:User::go()"][1]["text"] = "Relay::log(\"Relays\")".into();
    let merged = compare(&old, &new, &[("cpp:app::Relay", "cpp:app::Solid")]);
    assert_eq!(listed(&merged, "items"), ["changed cpp:app::Solid name"]);
}

#[test]
fn a_longer_word_is_another_name() {
    let (old, mut new) = (classes("Relay", "a.h"), classes("Solid", "a.h"));
    new["bodies"]["cpp:User::go()"][1]["text"] = "Solid::log(\"Solids\")".into();
    let merged = compare(&old, &new, &[("cpp:app::Relay", "cpp:app::Solid")]);
    assert_eq!(listed(&merged, "items"), ["changed cpp:app::Solid name", "changed cpp:User::go() body"]);
}

#[test]
fn a_body_without_calls_says_nothing_about_a_name() {
    let (old, new) = (graph(&[("a()", "return 1")]), graph(&[("b()", "return 1")]));
    assert_eq!(compare(&old, &new, &[])["suggestions"], json!([]));
    let (old, new) = (graph(&[("a()", "call f() -> f()")]), graph(&[("b()", "call f() -> f()")]));
    assert_eq!(compare(&old, &new, &[])["suggestions"], json!([{"from": "cpp:a()", "to": "cpp:b()", "because": "body"}]));
}

#[test]
fn a_new_name_that_was_another_classs_old_one() {
    let class = |id: &str, name: &str| json!({"id": id, "kind": "class", "name": name, "at": [at("a.cpp", 1)]});
    let field = |owner: &str, of: &str| {
        json!({"id": format!("{owner}::x"), "kind": "field", "name": "x", "declared_in": owner, "visibility": "public",
               "type": {"text": of}, "at": [at("a.cpp", 1)]})
    };
    let with = |items: Value| {
        let mut all = graph(&[]);
        all["items"] = items;
        all
    };
    // a::A becomes a::B, and b::B becomes b::C
    let old = with(json!([class("cpp:a::A", "A"), field("cpp:a::A", "A*"), class("cpp:b::B", "B"), field("cpp:b::B", "B*")]));
    let new = with(json!([class("cpp:a::B", "B"), field("cpp:a::B", "B*"), class("cpp:b::C", "C"), field("cpp:b::C", "C*")]));
    let merged = compare(&old, &new, &[("cpp:a::A", "cpp:a::B"), ("cpp:b::B", "cpp:b::C")]);
    assert_eq!(listed(&merged, "items"), ["changed cpp:a::B name", "changed cpp:b::C name"]);
}

#[test]
fn methods_are_suggested_by_name_or_by_body() {
    let old = classes("Relay", "a.h");
    let mut new = old.clone();
    let id = "cpp:app::Relay::on(int)";
    new["items"][3]["id"] = id.into();
    new["items"][3]["params"] = json!([{"type": {"text": "int"}}]);
    new["bodies"] = json!({id: steps("call other()"), "cpp:User::go()": new["bodies"]["cpp:User::go()"]});
    new["bodies"]["cpp:User::go()"][0]["to"] = json!([id]);
    let merged = compare(&old, &new, &[]);
    assert_eq!(merged["suggestions"], json!([{"from": "cpp:app::Relay::on()", "to": id, "because": "name"}]));
    let merged = compare(&old, &new, &[("cpp:app::Relay::on()", id)]);
    assert_eq!(listed(&merged, "items"), ["changed cpp:app::Relay::on(int) params body"]);

    let id = "cpp:app::Relay::start()";
    let mut new = old.clone();
    new["items"][3]["id"] = id.into();
    new["items"][3]["name"] = "start".into();
    new["bodies"] = json!({id: old["bodies"]["cpp:app::Relay::on()"], "cpp:User::go()": new["bodies"]["cpp:User::go()"]});
    new["bodies"]["cpp:User::go()"][0]["to"] = json!([id]);
    new["bodies"]["cpp:User::go()"][0]["text"] = "heater.start()".into();
    let merged = compare(&old, &new, &[]);
    assert_eq!(merged["suggestions"], json!([{"from": "cpp:app::Relay::on()", "to": id, "because": "body"}]));
    // Its callers only follow the new name
    let merged = compare(&old, &new, &[("cpp:app::Relay::on()", id)]);
    assert_eq!(listed(&merged, "items"), ["changed cpp:app::Relay::start() name"]);
}

#[test]
fn a_rename_that_makes_no_sense_is_refused() {
    let (old, new) = (classes("Relay", "a.h"), classes("Solid", "a.h"));
    let ask = |pairs: &[(&str, &str)]| {
        let pairs: Vec<_> = pairs.iter().map(|(old, new)| (old.to_string(), new.to_string())).collect();
        diff(old.to_string().as_bytes(), new.to_string().as_bytes(), &pairs).unwrap_err()
    };
    assert!(ask(&[("cpp:app::Relay", "cpp:nothing")]).contains("has to be in"));
    assert!(ask(&[("cpp:app::Relay", "cpp:User")]).contains("in both graphs"));
    assert!(ask(&[("cpp:app::Relay", "cpp:app::Solid::on()")]).contains("another kind"));
    assert!(ask(&[("cpp:app::Relay", "cpp:app::Solid"), ("cpp:app::Relay", "cpp:app::Solid")]).contains("another rename"));
}

#[test]
fn a_wrong_graph_is_refused() {
    let good = classes("Relay", "a.h");
    let mut bad = good.clone();
    bad["links"][0]["to"] = "cpp:nothing".into();
    let refused = diff(good.to_string().as_bytes(), bad.to_string().as_bytes(), &[]).unwrap_err();
    assert!(refused.starts_with("the new graph is wrong, at "), "{refused}");
    assert!(diff(b"{", good.to_string().as_bytes(), &[]).unwrap_err().starts_with("the old graph can't be read"));
}
