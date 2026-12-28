//! Which old id counts as which new one, and what to suggest.

use super::steps::Tree;
use super::{id, places, text, Object, Side};
use crate::views;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap, HashSet};

/// The last part of a full name, without parameter types.
fn title(id: &str) -> &str {
    let full = id.split_once(':').map_or(id, |(_, full)| full);
    let full = match full.rfind(" [") {
        Some(at) if full.ends_with(']') => &full[..at],
        _ => full,
    };
    let last = full.rsplit("(anonymous)").next().unwrap_or(full);
    let last = last.split('(').next().unwrap_or_default().rsplit("::").next().unwrap_or_default();
    if last.is_empty() { full } else { last }
}

fn language(id: &str) -> &str {
    id.split(':').next().unwrap_or_default()
}

/// The text with some of its words replaced. A word is a whole name.
fn swap<'a>(text: &str, to: impl Fn(&str) -> Option<&'a str>) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(first) = rest.chars().next() {
        let part = |c: char| c.is_alphanumeric() || c == '_';
        let end = rest.find(|c| part(c) != part(first)).unwrap_or(rest.len());
        let (word, after) = rest.split_at(end);
        out.push_str(to(word).filter(|_| part(first)).unwrap_or(word));
        rest = after;
    }
    out
}

/// What's inside `owner`, without the owner's own name, so that a renamed class still has the same.
fn key_in(owner: &str, id: &str) -> Option<String> {
    let rest = id.strip_prefix(owner)?.strip_prefix("::")?;
    let own = title(owner);
    Some(swap(rest, |word| (word == own).then_some("@")))
}

pub struct Renames {
    /// Old ids that now have another one.
    ids: HashMap<String, String>,
    /// The new ids of the renames that were asked for. The others follow from them.
    chosen: HashSet<String>,
    /// Old class names and their new ones.
    words: HashMap<String, String>,
    /// Those that aren't also a new name of some class.
    left: HashMap<String, String>,
    /// The new id of a renamed method or function, with its old and new name.
    calls: HashMap<String, (String, String)>,
}

impl Renames {
    pub fn new(old: &[Object], new: &[Object], accepted: &[(String, String)]) -> Result<Renames, String> {
        let before: HashMap<&str, &Object> = old.iter().map(|item| (id(item), item)).collect();
        let after: HashMap<&str, &Object> = new.iter().map(|item| (id(item), item)).collect();
        let mut all = Renames {
            ids: HashMap::new(),
            chosen: HashSet::new(),
            words: HashMap::new(),
            left: HashMap::new(),
            calls: HashMap::new(),
        };
        for (from, to) in accepted {
            let (Some(was), Some(is)) = (before.get(from.as_str()), after.get(to.as_str())) else {
                return Err(format!("{from} can't become {to}: the first has to be in the old graph and the second in the new one"));
            };
            if after.contains_key(from.as_str()) || before.contains_key(to.as_str()) {
                return Err(format!("{from} can't become {to}, because one of them is in both graphs"));
            }
            if was["kind"] != is["kind"] {
                return Err(format!("{from} can't become {to}, because it's another kind of item"));
            }
            if all.ids.contains_key(from) || !all.chosen.insert(to.clone()) {
                return Err(format!("{from} can't become {to}, because one of them is in another rename"));
            }
            all.ids.insert(from.clone(), to.clone());
            let (name, now) = (text(was, "name").to_string(), text(is, "name").to_string());
            if was["kind"] == "class" {
                if name != now {
                    all.words.insert(name, now);
                }
            } else {
                all.calls.insert(to.clone(), (name, now));
            }
        }
        let news: HashSet<&String> = all.words.values().collect();
        all.left = all.words.iter().filter(|(old, _)| !news.contains(old)).map(|(old, new)| (old.clone(), new.clone())).collect();
        all.follow(old, new, &before, &after, accepted);
        Ok(all)
    }

    /// What's in a renamed class goes along, and so do ids with its name between the parameters.
    fn follow(
        &mut self,
        old: &[Object],
        new: &[Object],
        before: &HashMap<&str, &Object>,
        after: &HashMap<&str, &Object>,
        accepted: &[(String, String)],
    ) {
        let mut used: HashSet<String> = self.chosen.clone();
        let mut classes: Vec<_> = accepted.iter().filter(|(from, _)| before[from.as_str()]["kind"] == "class").collect();
        // An inner class that's renamed too decides for what's in it
        classes.sort_by_key(|(from, _)| std::cmp::Reverse(from.len()));
        for (from, to) in classes {
            let free = |id: &&str| !before.contains_key(id);
            let there: HashMap<String, &str> =
                new.iter().map(id).filter(free).filter_map(|id| Some((key_in(to, id)?, id))).collect();
            for item in old {
                let here = id(item);
                if self.ids.contains_key(here) || after.contains_key(here) {
                    continue;
                }
                let Some(now) = key_in(from, here).and_then(|key| there.get(&key).copied()) else { continue };
                if after[now]["kind"] == item["kind"] && used.insert(now.to_string()) {
                    self.ids.insert(here.to_string(), now.to_string());
                }
            }
        }
        if self.words.is_empty() {
            return;
        }
        for item in old {
            let here = id(item);
            if self.ids.contains_key(here) || after.contains_key(here) {
                continue;
            }
            let now = swap(here, |word| self.words.get(word).map(String::as_str));
            let fits = after.get(now.as_str()).is_some_and(|is| is["kind"] == item["kind"]);
            if fits && !before.contains_key(now.as_str()) && used.insert(now.clone()) {
                self.ids.insert(here.to_string(), now);
            }
        }
    }

    pub fn id<'a>(&'a self, id: &'a str, side: Side) -> &'a str {
        match side {
            Side::Old => self.ids.get(id).map_or(id, String::as_str),
            Side::New => id,
        }
    }

    pub fn chosen(&self, id: &str) -> bool {
        self.chosen.contains(id)
    }

    /// Code or a comment with the new names of renamed classes, to compare it.
    pub fn words(&self, text: &str, side: Side) -> String {
        let names = if side == Side::Old { &self.words } else { &self.left };
        if names.is_empty() {
            return text.to_string();
        }
        swap(text, |word| names.get(word).map(String::as_str))
    }

    /// The text of a call, with the new name of a renamed method it reaches.
    pub fn call(&self, text: &str, to: &[String], side: Side) -> String {
        let text = self.words(text, side);
        if side == Side::New || self.calls.is_empty() {
            return text;
        }
        let names: Vec<_> = to.iter().filter_map(|id| self.calls.get(id)).collect();
        swap(&text, |word| names.iter().find(|(old, _)| old == word).map(|(_, new)| new.as_str()))
    }

    /// An old entry whose references are to the new ids. Its own id and texts stay.
    pub fn refer(&self, entry: &Object) -> Object {
        let refer = |(key, value): (&String, &Value)| {
            let value = match (key.as_str(), value) {
                ("declared_in" | "item" | "from" | "to" | "via", Value::String(id)) => self.id(id, Side::Old).into(),
                (_, Value::Object(inner)) => self.refer(inner).into(),
                (_, Value::Array(list)) => {
                    list.iter().map(|one| one.as_object().map_or_else(|| one.clone(), |one| self.refer(one).into())).collect()
                }
                _ => value.clone(),
            };
            (key.clone(), value)
        };
        entry.iter().map(refer).collect()
    }

    /// A value to compare: its texts with the new names. Its references have to be to new ids already.
    pub fn plain(&self, value: Option<&Value>, side: Side) -> Option<Value> {
        fn walk(all: &Renames, value: &Value, side: Side) -> Value {
            match value {
                Value::String(text) => all.words(text, side).into(),
                Value::Array(list) => list.iter().map(|one| walk(all, one, side)).collect(),
                Value::Object(inner) => {
                    let part = |(key, value): (&String, &Value)| {
                        (key.clone(), if key == "item" { value.clone() } else { walk(all, value, side) })
                    };
                    Value::Object(inner.iter().map(part).collect())
                }
                _ => value.clone(),
            }
        }
        value.map(|value| walk(self, value, side))
    }

    // ---- What to suggest ----

    /// Pairs of a gone item and a new one that may be the same. Nothing treats them as the same
    /// until they come back as accepted.
    pub fn suggest(
        &self,
        old: &[Object],
        new: &[Object],
        before: &HashMap<String, Vec<Tree>>,
        after: &HashMap<String, Vec<Tree>>,
    ) -> Vec<Value> {
        let is: HashSet<&str> = new.iter().map(id).collect();
        let was: HashSet<&str> = old.iter().map(|item| self.id(id(item), Side::Old)).collect();
        let gone: Vec<&Object> = old.iter().filter(|item| !is.contains(self.id(id(item), Side::Old))).collect();
        let fresh: Vec<&Object> = new.iter().filter(|item| !was.contains(id(item))).collect();
        let mut out = self.suggest_classes(old, new, &gone, &fresh);
        out.extend(suggest_code(self, &gone, &fresh, before, after));
        out
    }

    fn suggest_classes(&self, old: &[Object], new: &[Object], gone: &[&Object], fresh: &[&Object]) -> Vec<Value> {
        let class = |item: &&&Object| item["kind"] == "class";
        let members = |all: &[Object], owners: Vec<&str>, side: Side| {
            let mut found: BTreeMap<String, Vec<String>> = owners.iter().map(|id| (id.to_string(), vec![])).collect();
            for item in all {
                let owner = text(item, "declared_in");
                // A class's members don't include its inner classes, as in a saved view
                if item["kind"] != "class" {
                    if let Some(list) = found.get_mut(owner) {
                        list.extend(key_in(owner, id(item)).map(|key| self.words(&key, side)));
                    }
                }
            }
            for list in found.values_mut() {
                list.sort_unstable();
                list.dedup();
            }
            found
        };
        let before = members(old, gone.iter().filter(class).map(|item| id(item)).collect(), Side::Old);
        let after = members(new, fresh.iter().filter(class).map(|item| id(item)).collect(), Side::New);
        let mut having: HashMap<(&str, &str), Vec<&str>> = HashMap::new();
        for (id, keys) in &after {
            for key in keys {
                having.entry((language(id), key)).or_default().push(id);
            }
        }
        let mut pairs = vec![];
        for (from, keys) in &before {
            let mut shared: BTreeMap<&str, u32> = BTreeMap::new();
            for key in keys {
                for to in having.get(&(language(from), key.as_str())).into_iter().flatten() {
                    *shared.entry(to).or_default() += 1;
                }
            }
            for (to, shared) in shared {
                pairs.push(json!({
                    "old": from, "new": to, "shared": shared, "before": keys.len(), "after": after[to].len(),
                    "same_title": title(from) == title(to),
                }));
            }
        }
        if pairs.is_empty() {
            return vec![];
        }
        let answer = views::answer(json!({"ask": "suggest", "pairs": pairs}).to_string().as_bytes());
        let answer: Value = answer.ok().and_then(|text| serde_json::from_str(&text).ok()).unwrap_or_default();
        let chosen = answer["pairs"].as_array().into_iter().flatten().filter_map(Value::as_u64);
        chosen
            .map(|at| {
                let pair = &pairs[at as usize];
                let of = pair["before"].as_u64().max(pair["after"].as_u64());
                json!({"from": pair["old"], "to": pair["new"], "because": "members", "shared": pair["shared"], "of": of})
            })
            .collect()
    }
}

/// Methods and functions: the same steps under another name, or the same name with other parameters.
/// Only if there's one choice on both sides.
fn suggest_code(
    renames: &Renames,
    gone: &[&Object],
    fresh: &[&Object],
    before: &HashMap<String, Vec<Tree>>,
    after: &HashMap<String, Vec<Tree>>,
) -> Vec<Value> {
    let code = |item: &&Object| item["kind"] == "method" || item["kind"] == "function";
    // A method stays in its class. A function may move, which can change its id
    let around = |item: &Object, side: Side| {
        let owner = item.get("declared_in").and_then(Value::as_str).map(|owner| renames.id(owner, side).to_string());
        (language(id(item)).to_string(), owner)
    };
    let mut out = vec![];
    let mut used: HashSet<&str> = HashSet::new();
    for because in ["body", "name"] {
        let sign = |item: &Object, side: Side, bodies: &HashMap<String, Vec<Tree>>| match because {
            "body" => {
                let body = bodies.get(renames.id(id(item), side))?;
                let calls = body.iter().any(Tree::calls_something);
                calls.then(|| body.iter().map(|step| step.key.to_string()).collect::<Vec<_>>().join(" "))
            }
            _ => {
                let place = if item["kind"] == "function" { places(item).first()?.0 } else { "" };
                Some(format!("{place} {}", text(item, "name")))
            }
        };
        type Found<'a> = BTreeMap<((String, Option<String>), String), [Vec<&'a str>; 2]>;
        let mut found: Found = BTreeMap::new();
        for (items, side, bodies) in [(gone, Side::Old, before), (fresh, Side::New, after)] {
            for item in items.iter().filter(|item| code(item) && !used.contains(id(item))) {
                if let Some(sign) = sign(item, side, bodies) {
                    found.entry((around(item, side), sign)).or_default()[side as usize].push(id(item));
                }
            }
        }
        for [from, to] in found.into_values() {
            if let ([from], [to]) = (&from[..], &to[..]) {
                used.extend([*from, *to]);
                out.push(json!({"from": from, "to": to, "because": because}));
            }
        }
    }
    out
}
