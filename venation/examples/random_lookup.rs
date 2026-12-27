//! Makes up names, aliases and classes, follows some of them with `lookup`, and prints the
//! questions and answers for `lean/Replay.lean`, which asks its model the same.
//!
//!     cargo run --example random_lookup -- COUNT SEED > asked.json

use serde_json::{json, Value as Json};
use std::collections::BTreeMap;
use venation::facts::{Ref, Type};
use venation::lookup::{methods_named, Names, Value};

/// SplitMix64: small, and the same everywhere.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, limit: usize) -> usize {
        (self.next() % limit as u64) as usize
    }

    fn one_in(&mut self, times: usize) -> bool {
        self.below(times) == 0
    }

    fn some<T>(&mut self, most: usize, mut make: impl FnMut(&mut Self) -> T) -> Vec<T> {
        (0..self.below(most + 1)).map(|_| make(self)).collect()
    }

    /// Few parts and few letters, so that names often lead somewhere.
    fn name(&mut self) -> String {
        let parts: Vec<_> = (0..1 + self.below(3)).map(|_| ["a", "b", "c", "d"][self.below(4)]).collect();
        parts.join("::")
    }

    fn names(&mut self) -> Vec<String> {
        (0..1 + self.below(3)).map(|_| self.name()).collect()
    }

    fn reference(&mut self) -> Ref {
        let start = if self.one_in(4) { "::" } else { "" };
        Ref { text: format!("{start}{}", self.name()), candidates: self.names(), loose: self.one_in(2) }
    }

    fn kind(&mut self, depth: usize) -> Type {
        let mut kind = Type::default();
        match self.below(if depth == 0 { 8 } else { 12 }) {
            0 => kind.is_self = true,
            1 => {}
            2..=7 => kind.name = Some(self.reference()),
            8 | 9 => kind.through = Some(Box::new(self.kind(depth - 1))),
            _ => kind.bounds = Some(self.some(3, |random| random.kind(depth - 1))),
        }
        kind
    }
}

/// A full name as the model has it: a number for each part.
fn parts(name: &str) -> Vec<usize> {
    name.split("::").map(|part| "abcd".find(part).expect("it's one of the letters")).collect()
}

fn kind_json(kind: &Type) -> Json {
    if kind.is_self {
        json!({"self": true})
    } else if let Some(bounds) = &kind.bounds {
        json!({"generic": bounds.iter().map(kind_json).collect::<Vec<_>>()})
    } else if let Some(to) = &kind.through {
        json!({"through": kind_json(to)})
    } else if let Some(name) = &kind.name {
        let candidates: Vec<_> = name.candidates.iter().map(|name| parts(name)).collect();
        json!({"named": candidates, "ending": name.loose.then(|| parts(name.text.trim_start_matches("::")))})
    } else {
        json!({})
    }
}

/// One program and some questions about it. `tally` counts what the answers were.
fn program(random: &mut Random, tally: &mut BTreeMap<&str, usize>) -> Json {
    const FILES: [&str; 3] = ["0", "1", "2"];
    let count = 1 + random.below(8);
    let fulls: Vec<_> = (0..count).map(|_| random.name()).collect();
    let files: Vec<_> = (0..count).map(|_| random.below(3)).collect();
    let bases: Vec<Vec<usize>> = (0..count).map(|_| random.some(2, |random| random.below(count))).collect();
    let type_aliases: BTreeMap<_, _> = random.some(5, |random| (random.name(), random.kind(2))).into_iter().collect();
    let name_aliases: BTreeMap<_, _> = random.some(4, |random| (random.name(), random.reference())).into_iter().collect();
    let globs: BTreeMap<_, _> =
        random.some(4, |random| (random.name(), vec![random.reference(), random.reference()])).into_iter().collect();

    let mut names = Names::default();
    let mut classes: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (class, full) in fulls.iter().enumerate() {
        names.classes.or_add(full, Vec::new).push(class);
        names.file_of.push(FILES[files[class]]);
        classes.entry(full).or_default().push(class);
    }
    // The order matters when several names have the same ending
    let mut in_order: Vec<_> = classes.iter().collect();
    in_order.sort_by_key(|(_, ids)| ids[0]);
    for (full, kind) in &type_aliases {
        names.type_aliases.or_add(full, || kind);
    }
    names.name_aliases = name_aliases.iter().map(|(full, name)| (&**full, name)).collect();
    names.globs = globs.iter().map(|(scope, names)| (&**scope, names.iter().collect())).collect();

    let kinds: Vec<_> = (0..12).map(|_| random.kind(3)).collect();
    let mut reaches = Vec::new();
    for kind in &kinds {
        let me = (!random.one_in(3)).then(|| random.below(count));
        let file = random.below(3);
        let reach = names.reach(&Value::Typed { kind, me }, FILES[file]);
        let what = match reach.classes.len() {
            0 => "types that lead nowhere",
            _ if reach.by_ending => "types found by their ending",
            _ if reach.generic => "generic types",
            1 => "types that lead to one class",
            _ => "types that lead to several",
        };
        *tally.entry(what).or_default() += 1;
        reaches.push(json!({"type": kind_json(kind), "me": me, "file": file,
                            "answer": [reach.classes, reach.generic, reach.by_ending]}));
    }

    let functions: Vec<_> = random.some(8, |random| (random.below(count), random.below(3), random.one_in(2)));
    let mut methods = Vec::new();
    for _ in 0..6 {
        let (start, name) = (random.below(count), random.below(3));
        let of = |class: usize| {
            let all = functions.iter().enumerate();
            all.filter(|(_, method)| (method.0, method.1) == (class, name)).map(|(i, _)| i).collect()
        };
        let mut found = methods_named(start, of, |class| &bases[class], |method| functions[method].2);
        found.sort();
        *tally.entry(if found.is_empty() { "names with no method" } else { "names with a method" }).or_default() += 1;
        methods.push(json!({"class": start, "name": name, "answer": found}));
    }

    let names_json = |names: &[&Ref]| -> Vec<_> {
        names.iter().flat_map(|name| &name.candidates).map(|name| parts(name)).collect()
    };
    json!({
        "language": "random",
        "overriding_makes_virtual": false,
        "classes": bases.iter().zip(&files).map(|(bases, file)| json!({"bases": bases, "file": file})).collect::<Vec<_>>(),
        "functions": functions.iter().map(|(owner, name, is_trait)| json!({
            "owner": owner, "name": name, "params": 0, "suffix": 0,
            "virtual": false, "static": false, "trait": is_trait})).collect::<Vec<_>>(),
        "names": {
            "classes": in_order.iter().map(|(full, ids)| json!([parts(full), ids])).collect::<Vec<_>>(),
            "type_aliases": type_aliases.iter().map(|(full, kind)| json!([parts(full), kind_json(kind)])).collect::<Vec<_>>(),
            "name_aliases": name_aliases.iter().map(|(full, name)| json!([parts(full), names_json(&[name])])).collect::<Vec<_>>(),
            "globs": globs.iter().map(|(scope, names)| {
                json!([parts(scope), names_json(&names.iter().collect::<Vec<_>>())])
            }).collect::<Vec<_>>(),
        },
        "calls": [], "reaches": reaches, "methods": methods,
    })
}

fn main() {
    let numbers: Vec<u64> = std::env::args().skip(1).map(|arg| arg.parse().expect("a number")).collect();
    let [count, seed] = numbers[..] else { panic!("usage: random_lookup COUNT SEED") };
    let mut random = Random(seed);
    let mut tally = BTreeMap::new();
    let programs: Vec<_> = (0..count).map(|_| program(&mut random, &mut tally)).collect();
    println!("{}", Json::from(programs));
    for (what, times) in tally {
        eprintln!("{times:8} {what}");
    }
}
