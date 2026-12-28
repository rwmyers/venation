//! What changed between two graphs, as one merged graph. It has everything that's in either, and
//! what isn't the same says so in `change`. `DIFF.md` describes it.
//!
//! This part is tested, not proven. Only the choice of which class renames to suggest is the
//! proven one, from `core/src/views.rs`.

mod renames;
mod steps;

use crate::{check, json};
use renames::Renames;
use serde::Deserialize;
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use steps::{Kinds, Names, Tree};

type Object = Map<String, Value>;

#[derive(Deserialize)]
struct Graph {
    version: u32,
    project: String,
    commit: Option<String>,
    files: Vec<Object>,
    items: Vec<Object>,
    links: Vec<Object>,
    bodies: BTreeMap<String, Value>,
}

/// Which graph something is in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Side {
    Old,
    New,
}

fn text<'a>(object: &'a Object, key: &str) -> &'a str {
    object.get(key).and_then(Value::as_str).unwrap_or_default()
}

fn id(item: &Object) -> &str {
    text(item, "id")
}

/// Compares two graph files. `renames` pairs old ids with new ones that count as the same item.
pub fn diff(old: &[u8], new: &[u8], renames: &[(String, String)]) -> Result<String, String> {
    for (name, graph) in [("old", old), ("new", new)] {
        let answer = check::check(graph).map_err(|why| format!("the {name} graph can't be read: {why}"))?;
        if let Some(broken) = answer.broken {
            return Err(format!("the {name} graph is wrong, at {}: {}", broken.place, check::meaning(&broken.problem.rule)));
        }
    }
    json::deep(old, |old| {
        let old: Graph = json::typed(old)?;
        json::deep(new, |new| {
            let new: Graph = json::typed(new)?;
            Ok(merge(&old, &new, renames)?.to_string())
        })
    })
}

fn merge(old: &Graph, new: &Graph, accepted: &[(String, String)]) -> Result<Value, String> {
    let renames = Renames::new(&old.items, &new.items, accepted)?;
    let mut kinds = Kinds::default();
    let (before, after) = (trees(old, Side::Old, &renames, &mut kinds), trees(new, Side::New, &renames, &mut kinds));
    let suggestions = renames.suggest(&old.items, &new.items, &before, &after);

    let mut bodies = Object::new();
    let mut touched = HashMap::new();
    let ids: BTreeMap<&str, ()> = before.keys().chain(after.keys()).map(|id| (id.as_str(), ())).collect();
    for id in ids.into_keys() {
        let none = vec![];
        let (body, change) = steps::merge(before.get(id).unwrap_or(&none), after.get(id).unwrap_or(&none));
        bodies.insert(id.to_string(), body);
        touched.insert(id, change);
    }

    let mut merged = json!({
        "format": "venation-diff",
        "version": 1,
        "project": new.project,
        "old": {"project": old.project, "version": old.version},
        "files": files(old, new),
        "items": items(old, new, &renames, &touched),
        "links": links(old, new, &renames),
        "bodies": bodies,
        "renames": accepted,
        "suggestions": suggestions,
    });
    if let Some(commit) = &new.commit {
        merged["commit"] = json!(commit);
    }
    if let Some(commit) = &old.commit {
        merged["old"]["commit"] = json!(commit);
    }
    Ok(merged)
}

fn trees(graph: &Graph, side: Side, renames: &Renames, kinds: &mut Kinds) -> HashMap<String, Vec<Tree>> {
    let names = Names { side, renames };
    graph.bodies.iter().map(|(id, body)| (renames.id(id, side).to_string(), steps::read(body, &names, kinds))).collect()
}

/// Puts what's gone after what came before it in the old list, or else first.
fn weave(kept: Vec<(String, Object)>, gone: Vec<(Option<String>, Object)>) -> Vec<Object> {
    let mut after: HashMap<Option<String>, Vec<Object>> = HashMap::new();
    for (anchor, entry) in gone {
        after.entry(anchor).or_default().push(entry);
    }
    let mut out = after.remove(&None).unwrap_or_default();
    for (key, entry) in kept {
        out.push(entry);
        out.extend(after.remove(&Some(key)).unwrap_or_default());
    }
    out
}

fn files(old: &Graph, new: &Graph) -> Vec<Object> {
    let before: HashSet<&str> = old.files.iter().map(|file| text(file, "path")).collect();
    let after: HashSet<&str> = new.files.iter().map(|file| text(file, "path")).collect();
    let kept = new.files.iter().map(|file| {
        let path = text(file, "path");
        let mut file = file.clone();
        if !before.contains(path) {
            file.insert("change".into(), "added".into());
        }
        (path.to_string(), file)
    });
    let mut last = None;
    let mut gone = vec![];
    for file in &old.files {
        let path = text(file, "path");
        if after.contains(path) {
            last = Some(path.to_string());
            continue;
        }
        let mut file = file.clone();
        file.insert("change".into(), "removed".into());
        gone.push((last.clone(), file));
    }
    weave(kept.collect(), gone)
}

/// An item's files with their roles. A move inside a file is no change.
fn places(item: &Object) -> Vec<(&str, &str)> {
    let places = item.get("at").and_then(Value::as_array).into_iter().flatten().filter_map(Value::as_object);
    let mut found: Vec<_> = places.map(|place| (text(place, "file"), text(place, "role"))).collect();
    found.sort_unstable();
    found.dedup();
    found
}

/// The files that moved as a whole: all that was in one, as far as it still exists, is in the other.
fn moved_files<'a>(old: &'a Graph, new: &'a Graph, pairs: &[(&'a Object, &'a Object)]) -> HashMap<&'a str, &'a str> {
    let before: HashSet<&str> = old.files.iter().map(|file| text(file, "path")).collect();
    let after: HashSet<&str> = new.files.iter().map(|file| text(file, "path")).collect();
    let mut found: HashMap<&str, Option<&str>> = HashMap::new();
    for (was, is) in pairs {
        let (was, is) = (places(was), places(is));
        if was.len() != is.len() {
            continue;
        }
        for role in ["declaration", "definition"] {
            let of = |places: &[(&'a str, &'a str)]| places.iter().filter(|place| place.1 == role).map(|place| place.0).collect::<Vec<_>>();
            if let ([from], [to]) = (&of(&was)[..], &of(&is)[..]) {
                if !after.contains(from) && !before.contains(to) {
                    let known = found.entry(from).or_insert(Some(to));
                    if *known != Some(*to) {
                        *known = None;
                    }
                }
            }
        }
    }
    found.into_iter().filter_map(|(from, to)| Some((from, to?))).collect()
}

fn items(old: &Graph, new: &Graph, renames: &Renames, touched: &HashMap<&str, steps::Change>) -> Vec<Object> {
    let before: HashMap<&str, &Object> = old.items.iter().map(|item| (renames.id(id(item), Side::Old), item)).collect();
    let after: HashSet<&str> = new.items.iter().map(id).collect();
    let pairs: Vec<_> = new.items.iter().filter_map(|item| Some((*before.get(id(item))?, item))).collect();
    let moved = moved_files(old, new, &pairs);

    let kept = new.items.iter().map(|item| {
        let mut out = item.clone();
        match before.get(id(item)) {
            None => {
                out.insert("change".into(), "added".into());
            }
            Some(was) => compare_items(was, item, &mut out, renames, &moved, touched),
        }
        (id(item).to_string(), out)
    });
    let kept = kept.collect();
    let mut last = None;
    let mut gone = vec![];
    for item in &old.items {
        let here = renames.id(id(item), Side::Old);
        if after.contains(here) {
            last = Some(here.to_string());
            continue;
        }
        let mut out = renames.refer(item);
        out.insert("change".into(), "removed".into());
        gone.push((last.clone(), out));
    }
    weave(kept, gone)
}

fn compare_items(
    was: &Object,
    is: &Object,
    out: &mut Object,
    renames: &Renames,
    moved: &HashMap<&str, &str>,
    touched: &HashMap<&str, steps::Change>,
) {
    let mut what: Vec<&str> = vec![];
    let mut old = Object::new();
    let mut keys: Vec<&String> = was.keys().chain(is.keys()).collect();
    keys.sort_unstable();
    keys.dedup();
    let referred = renames.refer(was);
    for key in keys {
        let same = match key.as_str() {
            // The id has it already, or it's compared below
            "id" | "at" | "declared_in" => true,
            // Being called the same is the one thing a rename changes for sure
            "name" if renames.chosen(id(is)) => was.get(key) == is.get(key),
            _ => renames.plain(referred.get(key), Side::Old) == renames.plain(is.get(key), Side::New),
        };
        if !same {
            what.push(key);
            old.insert(key.clone(), referred.get(key).cloned().unwrap_or(Value::Null));
        }
    }
    let follow = is.get("declared_in").is_some();
    let here = places(is);
    let mut there = places(was);
    if there != here {
        old.insert("at".into(), was["at"].clone());
    }
    if follow {
        // A member goes along when its file moves. The class says so
        for place in &mut there {
            place.0 = moved.get(place.0).copied().unwrap_or(place.0);
        }
        there.sort_unstable();
    }
    if there != here {
        what.push("at");
    }
    match touched.get(id(is)) {
        Some(steps::Change::Steps) => what.push("body"),
        Some(steps::Change::Targets) => what.push("targets"),
        _ => {}
    }
    if id(was) != id(is) {
        old.insert("id".into(), was["id"].clone());
    }
    if !what.is_empty() {
        let only = |some: &[&str]| what.iter().all(|key| some.contains(key));
        let change = if only(&["doc"]) { "doc" } else if only(&["doc", "targets"]) { "targets" } else { "changed" };
        out.insert("change".into(), change.into());
        out.insert("what".into(), json!(what));
        // So that the old lines can be found
        old.entry("at").or_insert_with(|| was["at"].clone());
    }
    if !old.is_empty() {
        out.insert("was".into(), old.into());
    }
}

fn links(old: &Graph, new: &Graph, renames: &Renames) -> Vec<Object> {
    let key = |link: &Object, side: Side| {
        let refer = |key: &str| link.get(key).and_then(Value::as_str).map(|id| renames.id(id, side).to_string());
        let words = renames.plain(link.get("text"), side);
        (text(link, "kind").to_string(), refer("from"), refer("to"), refer("via"), words.map(|words| words.to_string()))
    };
    let sure = |link: &Object| (text(link, "certainty").to_string(), text(link, "why").to_string());
    let mut before: HashMap<_, Vec<&Object>> = HashMap::new();
    for link in &old.links {
        before.entry(key(link, Side::Old)).or_default().push(link);
    }
    let mut out = vec![];
    let mut late = vec![];
    // Those that are fully the same first, so that they don't take each other's partner
    for link in &new.links {
        let key = key(link, Side::New);
        let there = before.get_mut(&key).and_then(|there| {
            let at = there.iter().position(|was| sure(was) == sure(link))?;
            Some(there.remove(at))
        });
        if there.is_none() {
            late.push((out.len(), key));
        }
        out.push(link.clone());
    }
    for (at, key) in late {
        match before.get_mut(&key).and_then(Vec::pop) {
            None => out[at].insert("change".into(), "added".into()),
            Some(was) => {
                out[at].insert("was".into(), json!({"certainty": was["certainty"], "why": was.get("why")}));
                out[at].insert("change".into(), "changed".into())
            }
        };
    }
    for link in &old.links {
        let Some(there) = before.get_mut(&key(link, Side::Old)) else { continue };
        let Some(at) = there.iter().position(|was| std::ptr::eq(*was, link)) else { continue };
        there.remove(at);
        let mut gone = renames.refer(link);
        gone.insert("change".into(), "removed".into());
        out.push(gone);
    }
    out
}

#[cfg(test)]
mod tests;
