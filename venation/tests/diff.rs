//! `diff` on whole graphs. Taking out all that's new has to give back the old graph, and taking out
//! all that's gone the new one. The answers for canopy's firmware sample were written by hand from
//! its two versions.

use serde_json::{json, Map, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use venation::diff::diff;

fn read(path: &Path) -> Value {
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}

fn firmware(version: u32) -> Value {
    read(&Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/diff/firmware-v{version}.json")))
}

fn compare(old: &Value, new: &Value, renames: &[(String, String)]) -> Value {
    let merged = diff(old.to_string().as_bytes(), new.to_string().as_bytes(), renames).unwrap();
    serde_json::from_str(&merged).unwrap()
}

// ---- Back to the two graphs ----

#[derive(Clone, Copy, PartialEq)]
enum Side {
    Old,
    New,
}

/// An entry as one of the graphs had it, or nothing if it wasn't there.
fn back(entry: &Value, side: Side) -> Option<Map<String, Value>> {
    let mut entry = entry.as_object().unwrap().clone();
    let change = entry.remove("change");
    let change = change.as_ref().and_then(Value::as_str);
    let gone = if side == Side::Old { ["added", "moved_in"] } else { ["removed", "moved_out"] };
    if change.is_some_and(|change| gone.contains(&change)) {
        return None;
    }
    entry.remove("what");
    if let (Some(Value::Object(was)), Side::Old) = (entry.remove("was"), side) {
        for (key, value) in was {
            if value.is_null() { entry.remove(&key) } else { entry.insert(key, value) };
        }
    }
    Some(entry)
}

fn steps_back(steps: &Value, side: Side) -> Value {
    let step = |step: &Value| {
        let mut out = back(step, side)?;
        out.remove("line");
        for field in ["then", "else", "body"] {
            if let Some(body) = out.get(field) {
                let body = steps_back(body, side);
                // One that's empty on this side wasn't there
                if field == "else" && body == json!([]) { out.remove(field) } else { out.insert(field.into(), body) };
            }
        }
        for field in ["cases", "handlers"] {
            if let Some(list) = out.get(field).and_then(Value::as_array) {
                let list = list.iter().filter_map(|case| {
                    let mut case = back(case, side)?;
                    case["body"] = steps_back(&case["body"], side);
                    Some(Value::Object(case))
                });
                let list = list.collect();
                out.insert(field.into(), list);
            }
        }
        Some(Value::Object(out))
    };
    steps.as_array().unwrap().iter().filter_map(step).collect()
}

/// What to compare: without line numbers, and lists that have no order sorted.
fn plain(graph: &Value, side: Option<Side>) -> Value {
    let entries = |key: &str| {
        let list = graph[key].as_array().unwrap().iter();
        let mut list: Vec<Value> = match side {
            Some(side) => list.filter_map(|entry| back(entry, side)).map(Value::Object).collect(),
            None => list.cloned().collect(),
        };
        for place in list.iter_mut().filter_map(|entry| entry.get_mut("at")).flat_map(|at| at.as_array_mut().unwrap()) {
            place["line"] = 0.into();
            place["end"] = 0.into();
        }
        list.sort_by_key(Value::to_string);
        list
    };
    let bodies = graph["bodies"].as_object().unwrap().iter();
    // A graph without line numbers in its steps is what comes back for the new side of a graph without changes
    let bodies = bodies.map(|(id, steps)| (id.clone(), steps_back(steps, side.unwrap_or(Side::New)))).filter(|(_, steps)| *steps != json!([]));
    json!({
        "files": entries("files").iter().map(|file| file["path"].clone()).collect::<Vec<_>>(),
        "items": entries("items"), "links": entries("links"), "bodies": bodies.collect::<Map<_, _>>(),
    })
}

#[track_caller]
fn comes_back(old: &Value, new: &Value) {
    let merged = compare(old, new, &[]);
    for (side, graph) in [(Side::Old, old), (Side::New, new)] {
        let (found, expected) = (plain(&merged, Some(side)), plain(graph, None));
        for part in ["files", "items", "links", "bodies"] {
            assert!(found[part] == expected[part], "{part} are different: {}\n{}", found[part], expected[part]);
        }
    }
}

/// The samples, and the pinned projects in `.tools/` if they've been fetched.
fn graphs() -> BTreeMap<String, PathBuf> {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut found: BTreeMap<_, _> = (1..=3).map(|n| (format!("firmware v{n}"), here.join(format!("tests/diff/firmware-v{n}.json")))).collect();
    for name in ["notes", "sensor"] {
        found.insert(name.into(), here.join(format!("tests/facts/{name}.graph.json")));
    }
    for folder in here.join("../.tools/projects/graphs").read_dir().into_iter().flatten().flatten() {
        found.insert(format!("project {}", folder.file_name().to_string_lossy()), folder.path().join("graph.json"));
    }
    found
}

#[test]
fn a_graph_has_no_changes_against_itself() {
    for (name, path) in graphs() {
        let text = std::fs::read(&path).unwrap();
        let merged: Value = serde_json::from_str(&diff(&text, &text, &[]).unwrap()).unwrap();
        let graph: Value = serde_json::from_slice(&text).unwrap();
        for part in ["files", "items", "links", "bodies"] {
            assert!(merged[part] == graph[part], "{name}: {part} aren't the same");
        }
        assert_eq!(merged["suggestions"], json!([]), "{name}");
    }
}

#[test]
fn both_versions_come_back() {
    for (old, new) in [(1, 2), (2, 1), (2, 3), (3, 1)] {
        comes_back(&firmware(old), &firmware(new));
    }
    // Two projects that have nothing in common
    comes_back(&firmware(1), &read(&graphs()["sensor"]));
}

/// A small generator, so that a failure comes back.
struct Dice(u64);

impl Dice {
    fn roll(&mut self, sides: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % sides as u64) as usize
    }
}

/// Changes some steps: drops, repeats, moves, wraps or renames them.
fn shake(steps: &mut Vec<Value>, dice: &mut Dice) {
    for step in steps.iter_mut() {
        for field in ["then", "else", "body"] {
            if let Some(Value::Array(body)) = step.get_mut(field) {
                shake(body, dice);
            }
        }
        for field in ["cases", "handlers"] {
            if let Some(Value::Array(cases)) = step.get_mut(field) {
                if cases.len() > 1 && dice.roll(3) == 0 {
                    let at = dice.roll(cases.len());
                    if dice.roll(2) == 0 { drop(cases.remove(at)) } else { cases[at]["label"] = "Other".into() }
                }
                for case in cases {
                    shake(case["body"].as_array_mut().unwrap(), dice);
                }
            }
        }
        if step["step"] == "if" && step["else"] == json!([]) {
            step.as_object_mut().unwrap().remove("else");
        }
    }
    if steps.is_empty() {
        return;
    }
    for _ in 0..dice.roll(3) {
        let at = dice.roll(steps.len());
        let step = steps.remove(at);
        let to = dice.roll(steps.len() + 1);
        match dice.roll(6) {
            0 if !steps.is_empty() => {}
            1 => steps.splice(to..to, [step.clone(), step]).for_each(drop),
            2 => steps.insert(to, step),
            3 => steps.insert(at, json!({"step": "if", "line": 1, "condition": "wrapped", "then": [step]})),
            4 => steps.insert(at, json!({"step": "call", "line": 1, "text": "extra(1)", "to": [], "certainty": "unknown"})),
            _ if step["step"] == "call" => {
                let mut step = step;
                step["text"] = format!("{} + other(2)", step["text"].as_str().unwrap()).into();
                (step["to"], step["certainty"]) = (json!([]), "unknown".into());
                step.as_object_mut().unwrap().remove("why");
                steps.insert(at, step);
            }
            _ => steps.insert(at, step),
        }
    }
}

/// Compares a sample with an edited copy, both ways. Tells whether the edits did anything.
fn try_edits(old: &Value, seed: u64) -> bool {
    let mut dice = Dice(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let mut new = old.clone();
    for steps in new["bodies"].as_object_mut().unwrap().values_mut() {
        shake(steps.as_array_mut().unwrap(), &mut dice);
    }
    for item in new["items"].as_array_mut().unwrap() {
        if dice.roll(9) == 0 {
            item["doc"] = "Another comment".into();
        }
        if dice.roll(9) == 0 && item["kind"] != "class" {
            item["visibility"] = "protected".into();
        }
    }
    let links = new["links"].as_array_mut().unwrap();
    links.remove(dice.roll(links.len()));
    comes_back(old, &new);
    comes_back(&new, old);
    plain(old, None) != plain(&new, None)
}

#[test]
fn both_come_back_after_random_edits() {
    let sources = [firmware(2), read(&graphs()["notes"]), read(&graphs()["sensor"])];
    let workers = 6;
    let edits = std::env::var("EDITS").map_or(600, |edits| edits.parse().unwrap());
    let changed: usize = std::thread::scope(|scope| {
        let work = |first: u64| {
            let sources = &sources;
            move || (first..=edits).step_by(workers).filter(|seed| try_edits(&sources[*seed as usize % 3], *seed)).count()
        };
        let running: Vec<_> = (1..=workers as u64).map(|first| scope.spawn(work(first))).collect();
        running.into_iter().map(|worker| worker.join().unwrap()).sum()
    });
    assert!(changed as u64 > edits * 9 / 10, "{changed}");
}

// ---- The firmware sample ----

/// All that changed, one line each. What's in a class that's all new or all gone is left out.
fn listed(merged: &Value) -> Vec<String> {
    let items = merged["items"].as_array().unwrap();
    let change = |id: &Value| items.iter().find(|item| item["id"] == *id).and_then(|item| item["change"].as_str());
    let changed = items.iter().filter(|item| {
        let owner = change(&item["declared_in"]);
        let whole = matches!(owner, Some("added" | "removed")) && owner == item["change"].as_str();
        item.get("change").is_some() && !whole
    });
    let mut found: Vec<String> = changed
        .map(|item| {
            let what: Vec<_> = item["what"].as_array().into_iter().flatten().filter_map(Value::as_str).collect();
            let line = format!("{} {} {}", item["change"].as_str().unwrap(), item["id"].as_str().unwrap(), what.join(" "));
            line.trim_end().to_string()
        })
        .collect();
    found.sort();
    found
}

#[test]
fn firmware_v1_to_v2() {
    let merged = compare(&firmware(1), &firmware(2), &[]);
    let mut expected = vec![
        "added cpp:app::Buzzer",
        "added cpp:app::SolidStateHeater",
        "changed cpp:(anonymous)::onAlarm(int) body",
        "changed cpp:app::ControlTask::run() body",
        "changed cpp:drivers::Pin at",
        "changed cpp:main() body",
        "removed cpp:app::Logger",
        "removed cpp:app::RelayHeater",
        // It calls Heater::on, and the class that may run instead has another name
        "targets cpp:app::Thermostat::tick(int) targets",
    ];
    assert_eq!(listed(&merged), expected);
    let (old, new) = ("cpp:app::RelayHeater", "cpp:app::SolidStateHeater");
    assert_eq!(merged["suggestions"], json!([{"from": old, "to": new, "because": "members", "shared": 3, "of": 3}]));

    let merged = compare(&firmware(1), &firmware(2), &[(old.into(), new.into())]);
    expected.retain(|line| !line.contains("Heater") && !line.starts_with("targets"));
    expected.insert(3, "changed cpp:app::SolidStateHeater name at");
    assert_eq!(listed(&merged), expected);
    assert_eq!(merged["suggestions"], json!([]));
}

#[test]
fn firmware_v2_to_v3_is_only_comments() {
    let merged = compare(&firmware(2), &firmware(3), &[]);
    let changes = listed(&merged);
    assert_eq!(changes.len(), 37);
    assert!(changes.iter().all(|line| line.starts_with("doc ")), "{changes:?}");
    for part in ["files", "links", "bodies"] {
        assert!(!merged[part].to_string().contains("\"change\""), "{part}");
    }
}
