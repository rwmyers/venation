//! Following a name to a class, through aliases, globs, pointers and generic types.
//!
//! This isn't proven. `lean/Venation/Lookup.lean` describes the same thing, and
//! `tools/compare-lookup.sh` gives both the same random names and compares the answers. The
//! model leaves out `hides`, `element` and `mentions`.
//!
//! A class is its position in the linker's list.

use crate::facts::{Ref, Type};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

/// An alias can make a name longer each time it's followed, so a search stops for good after
/// this many names.
const MOST_NAMES: usize = 61;

/// How deep `mentions` looks into a type.
const DEEPEST_MENTION: usize = 8;

/// Everything one language's files say about names.
#[derive(Default)]
pub struct Names<'a> {
    /// Each full name's classes. Two files can use the same one.
    pub classes: Table<'a, Vec<usize>>,
    /// If two files have the same alias, the first one counts.
    pub type_aliases: Table<'a, &'a Type>,
    pub name_aliases: HashMap<&'a str, &'a Ref>,
    /// A scope, and what it can also look in.
    pub globs: HashMap<&'a str, Vec<&'a Ref>>,
    pub variables: HashMap<&'a str, &'a Type>,
    /// The file each class is in.
    pub file_of: Vec<&'a str>,
    /// Only used once the tables above are complete.
    meanings: Memo<'a, Meaning<'a>>,
}

/// What searches for names have found, because the same names come up many times.
pub struct Memo<'a, T>(RefCell<HashMap<&'a str, Option<T>>>);

impl<T> Default for Memo<'_, T> {
    fn default() -> Self {
        Memo(RefCell::default())
    }
}

/// A map that remembers the order its keys were added in.
pub struct Table<'a, T> {
    of: HashMap<&'a str, T>,
    order: Vec<&'a str>,
    /// The keys by their last part.
    by_last: HashMap<&'a str, Vec<&'a str>>,
}

impl<T> Default for Table<'_, T> {
    fn default() -> Self {
        Table { of: HashMap::new(), order: Vec::new(), by_last: HashMap::new() }
    }
}

impl<'a, T> Table<'a, T> {
    /// The value for a key, made with `new` if it isn't there yet.
    pub fn or_add(&mut self, key: &'a str, new: impl FnOnce() -> T) -> &mut T {
        self.of.entry(key).or_insert_with(|| {
            self.order.push(key);
            self.by_last.entry(last_part(key)).or_default().push(key);
            new()
        })
    }

    pub fn get(&self, key: &str) -> Option<&T> {
        self.of.get(key)
    }

    /// The keys that end in `::` and then `text`.
    fn ending_in(&self, text: &str) -> impl Iterator<Item = &'a str> + use<'_, 'a, T> {
        let ending = format!("::{text}");
        self.by_last.get(last_part(text)).into_iter().flatten().copied().filter(move |full| full.ends_with(&ending))
    }
}

fn last_part(full: &str) -> &str {
    full.rsplit_once("::").map_or(full, |(_, last)| last)
}

/// What a name can lead to.
#[derive(Clone)]
enum Meaning<'a> {
    Classes(Vec<usize>),
    /// An alias comes with its own name.
    Alias(&'a str, &'a Type),
}

/// What's known about an expression.
#[derive(Clone, Default, Debug)]
pub enum Value<'a> {
    #[default]
    Nothing,
    /// It has this type, and `me` is what "self" means in that type.
    Typed { kind: &'a Type, me: Option<usize> },
    /// It's one of these classes. There's at least one.
    Known(Vec<usize>),
}

/// The classes that something leads to.
#[derive(Default, Debug)]
pub struct Reach<'a> {
    pub classes: Vec<usize>,
    /// It went through a generic type.
    pub generic: bool,
    /// Only the end of a full name matched, not all of it.
    pub by_ending: bool,
    /// Methods that a pointer on the way answers itself.
    pub hides: HashSet<&'a str>,
}

/// Leaves out what's there already.
pub fn once<T: PartialEq>(items: impl IntoIterator<Item = T>) -> Vec<T> {
    let mut found = Vec::new();
    for item in items {
        if !found.contains(&item) {
            found.push(item);
        }
    }
    found
}

impl<'a> Names<'a> {
    /// The first candidate that leads somewhere. Each one starts a new search.
    /// `memo` is for searches with this `lookup` only.
    pub fn find<T: Clone>(
        &self,
        candidates: &'a [String],
        memo: &Memo<'a, T>,
        lookup: &dyn Fn(&str) -> Option<T>,
    ) -> Option<T> {
        candidates.iter().find_map(|name| {
            if let Some(known) = memo.0.borrow().get(&**name) {
                return known.clone();
            }
            let found = self.follow(name, lookup, &mut HashSet::new());
            memo.0.borrow_mut().insert(name, found.clone());
            found
        })
    }

    /// Looks a full name up, going through aliases and globs.
    fn follow<T>(
        &self,
        full: &str,
        lookup: &dyn Fn(&str) -> Option<T>,
        seen: &mut HashSet<String>,
    ) -> Option<T> {
        if seen.len() >= MOST_NAMES || !seen.insert(full.to_string()) {
            return None;
        }
        if let Some(found) = lookup(full) {
            return Some(found);
        }
        // Replaces the start of the name, and tries the longest start first
        let mut end = full.len();
        loop {
            let (start, rest) = full.split_at(end); // rest is empty or starts with "::"
            if let Some(alias) = self.name_aliases.get(start) {
                return alias.candidates.iter().find_map(|name| self.follow(&format!("{name}{rest}"), lookup, seen));
            }
            if !rest.is_empty() {
                for scope in self.globs.get(start).into_iter().flatten().flat_map(|glob| &glob.candidates) {
                    if let Some(found) = self.follow(&format!("{scope}{rest}"), lookup, seen) {
                        return Some(found);
                    }
                }
            }
            end = start.rfind("::")?;
        }
    }

    fn meaning(&self, name: &'a Ref) -> Option<Meaning<'a>> {
        self.find(&name.candidates, &self.meanings, &|full| match self.classes.get(full) {
            Some(classes) => Some(Meaning::Classes(classes.clone())),
            None => self.alias(full),
        })
    }

    fn alias(&self, full: &str) -> Option<Meaning<'a>> {
        self.type_aliases.of.get_key_value(full).map(|(name, kind)| Meaning::Alias(name, kind))
    }

    /// The type that a name is an alias for, if it's one.
    fn alias_of(&self, kind: &'a Type) -> Option<&'a Type> {
        match self.meaning(kind.name.as_ref()?)? {
            Meaning::Alias(_, kind) => Some(kind),
            Meaning::Classes(_) => None,
        }
    }

    /// What the longer full names that end this way lead to.
    fn ending_in(&self, text: &str) -> Meaning<'a> {
        let text = text.strip_prefix("::").unwrap_or(text);
        let found: Vec<_> = self.classes.ending_in(text).chain(self.type_aliases.ending_in(text)).collect();
        if let [only] = found[..] {
            if let Some(alias) = self.alias(only) {
                return alias;
            }
        }
        let classes = found.iter().filter_map(|full| self.classes.get(full)).flatten();
        Meaning::Classes(once(classes.copied()))
    }

    /// The classes a value leads to, through pointers, references and aliases. `file` is the
    /// one the code is in.
    pub fn reach(&self, value: &Value<'a>, file: &str) -> Reach<'a> {
        match value {
            Value::Nothing => Reach::default(),
            Value::Known(classes) => Reach { classes: classes.clone(), ..Reach::default() },
            Value::Typed { kind, me } => self.reach_type(kind, *me, file, &mut HashSet::new()),
        }
    }

    /// An alias can lead back to itself. `followed` has those it went through, and following
    /// each one once finds all there is to find.
    fn reach_type(
        &self,
        kind: &'a Type,
        me: Option<usize>,
        file: &str,
        followed: &mut HashSet<&'a str>,
    ) -> Reach<'a> {
        let mut reach = Reach::default();
        let mut kind = kind;
        loop {
            reach.hides.extend(kind.hides.iter().map(String::as_str));
            if kind.is_self {
                reach.classes.extend(me);
                return reach;
            }
            if let Some(bounds) = &kind.bounds {
                reach.generic = true;
                for bound in bounds {
                    let one = self.reach_type(bound, me, file, followed);
                    reach.classes.extend(one.classes);
                    reach.by_ending |= one.by_ending;
                }
                reach.classes = once(reach.classes);
                return reach;
            }
            if let Some(to) = &kind.through {
                kind = to;
                continue;
            }
            let Some(name) = &kind.name else { return reach };
            let (meaning, by_ending) = match self.meaning(name) {
                Some(meaning) => (meaning, false),
                None if name.loose => (self.ending_in(&name.text), true),
                None => return reach,
            };
            match meaning {
                Meaning::Alias(name, to) => {
                    if !followed.insert(name) {
                        return reach;
                    }
                    kind = to;
                }
                Meaning::Classes(classes) => {
                    reach.by_ending = by_ending && !classes.is_empty();
                    reach.classes = self.prefer_here(classes, file);
                    return reach;
                }
            }
        }
    }

    /// If some of the classes are in the file the code is in, it means those.
    pub fn prefer_here(&self, classes: Vec<usize>, file: &str) -> Vec<usize> {
        let here: Vec<_> = classes.iter().copied().filter(|class| self.file_of[*class] == file).collect();
        if here.is_empty() { classes } else { here }
    }

    /// What looping over a value, indexing it or unwrapping it gives.
    pub fn element(&self, value: &Value<'a>) -> Value<'a> {
        let Value::Typed { kind, me } = value else { return Value::Nothing };
        let mut kind = *kind;
        for _ in 0..12 {
            if let Some(element) = &kind.element {
                return Value::Typed { kind: element, me: *me };
            }
            kind = match (&kind.through, self.alias_of(kind)) {
                (Some(to), _) => to,
                (None, Some(alias)) => alias,
                (None, None) => break,
            };
        }
        Value::Nothing
    }

    /// Every project class that a type names, wherever it's nested, and how it got there.
    pub fn mentions(&self, kind: &'a Type, me: Option<usize>, file: &str) -> Vec<Mention> {
        let mut found = Vec::new();
        self.add_mentions(kind, me, file, 0, false, &mut found);
        found
    }

    fn add_mentions(
        &self,
        kind: &'a Type,
        me: Option<usize>,
        file: &str,
        depth: usize,
        generic: bool,
        found: &mut Vec<Mention>,
    ) {
        if depth > DEEPEST_MENTION {
            return;
        }
        if kind.is_self {
            found.extend(me.map(|class| Mention { class, among: 1, generic, by_ending: false }));
        } else if let Some(bounds) = &kind.bounds {
            for bound in bounds {
                self.add_mentions(bound, me, file, depth + 1, true, found);
            }
        } else if kind.name.is_some() {
            if let Some(alias) = self.alias_of(kind) {
                self.add_mentions(alias, me, file, depth + 1, generic, found);
            } else {
                let reach = self.reach_name(kind, me, file);
                found.extend(reach.classes.iter().map(|class| Mention {
                    class: *class,
                    among: reach.classes.len(),
                    generic: generic || reach.generic,
                    by_ending: reach.by_ending,
                }));
            }
        }
        for part in &kind.parts {
            self.add_mentions(part, me, file, depth + 1, generic, found);
        }
    }

    /// Where a type's own name leads, whatever it points to.
    fn reach_name(&self, kind: &'a Type, me: Option<usize>, file: &str) -> Reach<'a> {
        let Some(name) = &kind.name else { return Reach::default() };
        match self.meaning(name) {
            Some(Meaning::Classes(classes)) => {
                Reach { classes: self.prefer_here(classes, file), ..Reach::default() }
            }
            None if name.loose => match self.ending_in(&name.text) {
                Meaning::Classes(classes) => Reach {
                    by_ending: !classes.is_empty(),
                    classes: self.prefer_here(classes, file),
                    ..Reach::default()
                },
                Meaning::Alias(name, to) => self.reach_type(to, me, file, &mut HashSet::from([name])),
            },
            _ => Reach::default(),
        }
    }
}

/// A class that a type names.
pub struct Mention {
    pub class: usize,
    /// How many classes that name can mean.
    pub among: usize,
    pub generic: bool,
    pub by_ending: bool,
}

/// The methods with a name on these classes, or else on the nearest bases that have one. A
/// class's own go before those from a trait.
pub fn methods_named<'c>(
    start: usize,
    methods: impl Fn(usize) -> Vec<usize>,
    bases: impl Fn(usize) -> &'c [usize],
    is_trait: impl Fn(usize) -> bool,
) -> Vec<usize> {
    let (mut level, mut seen) = (vec![start], HashSet::from([start]));
    while !level.is_empty() {
        let found: Vec<_> = level.iter().flat_map(|class| methods(*class)).collect();
        if !found.is_empty() {
            let own: Vec<_> = found.iter().copied().filter(|method| !is_trait(*method)).collect();
            return if own.is_empty() { found } else { own };
        }
        level = level.iter().flat_map(|class| bases(*class)).copied().filter(|base| seen.insert(*base)).collect();
    }
    Vec::new()
}
