//! Compares the steps of one method in two graphs.

use super::renames::Renames;
use super::{text, Object, Side};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};

/// A step of a method.
pub struct Tree {
    step: String,
    line: u64,
    /// The field with the step's own words, such as a condition, and those words.
    head: Option<(&'static str, String)>,
    /// The words with the new names, to compare them.
    plain: String,
    /// What it calls, as new ids where there's one.
    to: Vec<String>,
    certainty: String,
    why: Option<String>,
    branches: Vec<Branch>,
    /// The same number means the same code. Where the calls go doesn't count.
    pub key: usize,
    /// The same number means the same code with the same targets.
    whole: usize,
    /// What the calls in it are written as, without what goes into them. Sorted.
    calls: Vec<String>,
}

struct Branch {
    /// The field it's in.
    field: &'static str,
    /// Its label, for a case or a handler, and the same with the new names.
    label: Option<(String, String)>,
    body: Vec<Tree>,
    key: usize,
    calls: Vec<String>,
}

/// Gives equal things equal numbers.
#[derive(Default)]
pub struct Kinds(HashMap<String, usize>);

impl Kinds {
    fn number(&mut self, of: String) -> usize {
        let next = self.0.len();
        *self.0.entry(of).or_insert(next)
    }
}

pub struct Names<'a> {
    pub side: Side,
    pub renames: &'a Renames,
}

/// What a call is written as, without what goes into it.
fn callee(text: &str) -> &str {
    if !text.ends_with(')') {
        return text;
    }
    let mut open = 0;
    for (at, c) in text.char_indices().rev() {
        match c {
            ')' => open += 1,
            '(' => open -= 1,
            _ => {}
        }
        if open == 0 {
            return &text[..at];
        }
    }
    text
}

pub fn read(body: &Value, names: &Names, kinds: &mut Kinds) -> Vec<Tree> {
    body.as_array().into_iter().flatten().filter_map(Value::as_object).map(|step| read_step(step, names, kinds)).collect()
}

fn read_step(step: &Object, names: &Names, kinds: &mut Kinds) -> Tree {
    let field = match text(step, "step") {
        "if" => "condition",
        "switch" => "on",
        _ => "text",
    };
    let head = step.get(field).and_then(Value::as_str).map(|words| (field, words.to_string()));
    let to = step.get("to").and_then(Value::as_array).into_iter().flatten().filter_map(Value::as_str);
    let to: Vec<String> = to.map(|id| names.renames.id(id, names.side).to_string()).collect();
    let words = head.as_ref().map_or("", |(_, words)| words);
    let plain = names.renames.call(words, &to, names.side);

    let mut branches = vec![];
    for field in ["then", "else", "body"] {
        if let Some(body) = step.get(field) {
            branches.push(Branch::new(field, None, read(body, names, kinds), kinds));
        }
    }
    for field in ["cases", "handlers"] {
        for one in step.get(field).and_then(Value::as_array).into_iter().flatten().filter_map(Value::as_object) {
            let label = text(one, "label").to_string();
            let same = names.renames.words(&label, names.side);
            branches.push(Branch::new(field, Some((label, same)), read(&one["body"], names, kinds), kinds));
        }
    }
    let step_name = text(step, "step").to_string();
    let parts = |of: fn(&Tree) -> usize| {
        let list = |branch: &Branch| {
            let body: Vec<_> = branch.body.iter().map(|step| of(step).to_string()).collect();
            format!("{} {:?} [{}]", branch.field, branch.label.as_ref().map(|label| &label.1), body.join(" "))
        };
        branches.iter().map(list).collect::<Vec<_>>().join(" ")
    };
    let certainty = text(step, "certainty").to_string();
    let why = step.get("why").and_then(Value::as_str).map(String::from);
    let key = kinds.number(format!("{step_name} {:?} {}", head.as_ref().map(|_| &plain), parts(|step| step.key)));
    let whole = kinds.number(format!("whole {key} {to:?} {certainty} {why:?} {}", parts(|step| step.whole)));
    let mut calls: Vec<String> = branches.iter().flat_map(|branch| branch.calls.iter().cloned()).collect();
    if step_name == "call" {
        calls.push(callee(&plain).to_string());
    }
    calls.sort_unstable();
    Tree {
        step: step_name,
        line: step.get("line").and_then(Value::as_u64).unwrap_or_default(),
        head,
        plain,
        to,
        certainty,
        why,
        branches,
        key,
        whole,
        calls,
    }
}

impl Branch {
    fn new(field: &'static str, label: Option<(String, String)>, body: Vec<Tree>, kinds: &mut Kinds) -> Branch {
        let steps: Vec<_> = body.iter().map(|step| step.key.to_string()).collect();
        let key = kinds.number(format!("branch {field} {:?} {}", label.as_ref().map(|label| &label.1), steps.join(" ")));
        let mut calls: Vec<String> = body.iter().flat_map(|step| step.calls.iter().cloned()).collect();
        calls.sort_unstable();
        Branch { field, label, body, key, calls }
    }
}

impl Tree {
    pub fn calls_something(&self) -> bool {
        !self.calls.is_empty()
    }
}

// ---- Lining up two lists ----

/// How many of the calls in two steps are the same: 0 for none, 10 for all.
fn shared(a: &[String], b: &[String]) -> u32 {
    if a.is_empty() || b.is_empty() {
        return 0;
    }
    let (mut i, mut j, mut same) = (0, 0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => i += 1,
            std::cmp::Ordering::Greater => j += 1,
            std::cmp::Ordering::Equal => (i, j, same) = (i + 1, j + 1, same + 1),
        }
    }
    (same * 20 / (a.len() + b.len())) as u32
}

/// How well an old thing fits a new one. 0 if they aren't the same thing.
trait Alike {
    fn same(&self, other: &Self) -> bool;
    fn fit(&self, other: &Self) -> u32;
}

impl Alike for Tree {
    fn same(&self, other: &Tree) -> bool {
        self.key == other.key
    }

    fn fit(&self, other: &Tree) -> u32 {
        if self.step != other.step {
            return 0;
        }
        if self.key == other.key {
            return 40;
        }
        match self.step.as_str() {
            "call" => if self.calls == other.calls { 20 } else { 0 },
            "return" => 5,
            _ => {
                let inside = shared(&self.calls, &other.calls);
                if self.step != "try" && self.plain == other.plain { 20 + inside } else if inside >= 5 { inside * 2 } else { 0 }
            }
        }
    }
}

impl Alike for Branch {
    fn same(&self, other: &Branch) -> bool {
        self.key == other.key
    }

    fn fit(&self, other: &Branch) -> u32 {
        if self.field != other.field {
            return 0;
        }
        let label = |branch: &Branch| branch.label.as_ref().map(|label| label.1.clone());
        let inside = shared(&self.calls, &other.calls);
        if label(self) == label(other) { 30 + inside } else if inside >= 5 { inside } else { 0 }
    }
}

/// More pairs than this to try, and only steps that are the same get lined up.
const MOST: usize = 4_000_000;

/// Which old thing goes with which new one, in order. What's only in one stands alone, old before new.
fn line_up<'a, T: Alike>(old: &'a [T], new: &'a [T]) -> Vec<(Option<&'a T>, Option<&'a T>)> {
    let start = old.iter().zip(new).take_while(|(a, b)| a.same(b)).count();
    let (a, b) = (&old[start..], &new[start..]);
    let end = a.iter().rev().zip(b.iter().rev()).take_while(|(a, b)| a.same(b)).count();
    let (a, b) = (&a[..a.len() - end], &b[..b.len() - end]);

    let mut out: Vec<_> = old[..start].iter().zip(new).map(|(a, b)| (Some(a), Some(b))).collect();
    let mut pairs = vec![];
    if a.len().saturating_mul(b.len()) <= MOST {
        // best[i][j] is the most that a[i..] and b[j..] can fit
        let wide = b.len() + 1;
        let mut fits = vec![0u32; (a.len() + 1) * wide];
        let mut best = vec![0u32; (a.len() + 1) * wide];
        for i in (0..a.len()).rev() {
            for j in (0..b.len()).rev() {
                let fit = a[i].fit(&b[j]);
                fits[i * wide + j] = fit;
                let together = if fit > 0 { fit + best[(i + 1) * wide + j + 1] } else { 0 };
                best[i * wide + j] = together.max(best[(i + 1) * wide + j]).max(best[i * wide + j + 1]);
            }
        }
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            let (fit, now) = (fits[i * wide + j], best[i * wide + j]);
            if fit > 0 && now == fit + best[(i + 1) * wide + j + 1] {
                pairs.push((i, j));
                (i, j) = (i + 1, j + 1);
            } else if now == best[(i + 1) * wide + j] {
                i += 1;
            } else {
                j += 1;
            }
        }
    } else {
        let mut from = 0;
        for (i, one) in a.iter().enumerate() {
            if let Some(ahead) = b[from..].iter().take(MOST / a.len()).position(|other| one.same(other)) {
                pairs.push((i, from + ahead));
                from += ahead + 1;
            }
        }
    }
    let (mut i, mut j) = (0, 0);
    for (to_i, to_j) in pairs.into_iter().chain([(a.len(), b.len())]) {
        out.extend(a[i..to_i].iter().map(|a| (Some(a), None)));
        out.extend(b[j..to_j].iter().map(|b| (None, Some(b))));
        if to_i < a.len() {
            out.push((Some(&a[to_i]), Some(&b[to_j])));
        }
        (i, j) = (to_i + 1, to_j + 1);
    }
    out.extend(old[old.len() - end..].iter().zip(&new[new.len() - end..]).map(|(a, b)| (Some(a), Some(b))));
    out
}

// ---- Merging ----

/// How much of a body isn't the same.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Change {
    None,
    /// The code reads the same, but a call goes somewhere else.
    Targets,
    Steps,
}

type Lined<'a> = (Option<&'a Tree>, Option<&'a Tree>);

/// One list of steps for both. A step that's the same has the new line.
pub fn merge(old: &[Tree], new: &[Tree]) -> (Value, Change) {
    let mut found = Alone::default();
    let top = line_up(old, new);
    find_alone(&top, &mut found);
    let moved = found.moved();
    let mut change = Change::None;
    let steps = top.iter().map(|pair| write(*pair, &moved, &mut change)).collect();
    (steps, change)
}

/// The steps that are only on one side.
#[derive(Default)]
struct Alone<'a> {
    old: Vec<&'a Tree>,
    new: Vec<&'a Tree>,
}

fn find_alone<'a>(list: &[Lined<'a>], found: &mut Alone<'a>) {
    for pair in list {
        match pair {
            (Some(a), Some(b)) => {
                if a.key != b.key {
                    for (a, b) in line_up(&a.branches, &b.branches) {
                        let none: &[Tree] = &[];
                        find_alone(&line_up(a.map_or(none, |a| &a.body), b.map_or(none, |b| &b.body)), found);
                    }
                }
            }
            (Some(a), None) => found.old.push(a),
            (None, Some(b)) => found.new.push(b),
            (None, None) => {}
        }
    }
}

type Moved = HashSet<*const Tree>;

impl<'a> Alone<'a> {
    /// Steps that left one place and came back the same in another. The largest ones first, so that
    /// a whole loop moves as one. A return is never one, because one is like another.
    fn moved(&self) -> Moved {
        fn all<'a>(steps: &[&'a Tree], out: &mut Vec<&'a Tree>) {
            for step in steps {
                out.push(step);
                all(&step.branches.iter().flat_map(|branch| &branch.body).collect::<Vec<_>>(), out);
            }
        }
        fn size(step: &Tree) -> usize {
            1 + step.branches.iter().flat_map(|branch| &branch.body).map(size).sum::<usize>()
        }
        fn mark(step: &Tree, moved: &mut Moved) {
            moved.insert(step);
            step.branches.iter().flat_map(|branch| &branch.body).for_each(|step| mark(step, moved));
        }
        let (mut before, mut after) = (vec![], vec![]);
        all(&self.old, &mut before);
        all(&self.new, &mut after);
        let mut there: HashMap<usize, Vec<&Tree>> = HashMap::new();
        for step in after.into_iter().rev() {
            there.entry(step.whole).or_default().push(step);
        }
        let mut before: Vec<_> = before.into_iter().map(|step| (size(step), step)).collect();
        before.sort_by_key(|(size, _)| std::cmp::Reverse(*size));
        let mut moved = Moved::new();
        for (_, step) in before {
            if step.step == "return" || moved.contains(&(step as *const Tree)) {
                continue;
            }
            let Some(there) = there.get_mut(&step.whole) else { continue };
            while let Some(other) = there.pop() {
                if !moved.contains(&(other as *const Tree)) {
                    mark(step, &mut moved);
                    mark(other, &mut moved);
                    break;
                }
            }
        }
        moved
    }
}

fn write(pair: Lined, moved: &Moved, change: &mut Change) -> Value {
    let (step, side) = match pair {
        (_, Some(new)) => (new, Side::New),
        (Some(old), None) => (old, Side::Old),
        (None, None) => return Value::Null,
    };
    let mut out = Object::new();
    out.insert("step".into(), step.step.as_str().into());
    out.insert("line".into(), step.line.into());
    if let Some((field, words)) = &step.head {
        out.insert(field.to_string(), words.as_str().into());
    }
    if step.step == "call" {
        out.insert("to".into(), json!(step.to));
        out.insert("certainty".into(), step.certainty.as_str().into());
        if let Some(why) = &step.why {
            out.insert("why".into(), why.as_str().into());
        }
    }
    let (mut what, mut was) = (vec![], Object::new());
    let branches = match pair {
        (Some(a), Some(b)) => {
            if a.plain != b.plain || a.head.is_some() != b.head.is_some() {
                let field = b.head.as_ref().or(a.head.as_ref()).map_or("text", |(field, _)| field);
                what.push("text");
                was.insert(field.into(), a.head.as_ref().map_or(Value::Null, |(_, words)| words.as_str().into()));
                *change = Change::Steps;
            }
            if (&a.to, &a.certainty, &a.why) != (&b.to, &b.certainty, &b.why) {
                what.push("targets");
                was.insert("to".into(), json!(a.to));
                was.insert("certainty".into(), a.certainty.as_str().into());
                was.insert("why".into(), json!(a.why));
                *change = (*change).max(Change::Targets);
            }
            line_up(&a.branches, &b.branches)
        }
        _ => {
            *change = Change::Steps;
            let is_moved = moved.contains(&(step as *const Tree));
            let word = match (side, is_moved) {
                (Side::Old, false) => "removed",
                (Side::New, false) => "added",
                (Side::Old, true) => "moved_out",
                (Side::New, true) => "moved_in",
            };
            out.insert("change".into(), word.into());
            step.branches.iter().map(|one| if side == Side::Old { (Some(one), None) } else { (None, Some(one)) }).collect()
        }
    };
    if !what.is_empty() {
        out.insert("change".into(), "changed".into());
        out.insert("what".into(), json!(what));
        was.insert("line".into(), pair.0.map(|old| old.line).into());
        out.insert("was".into(), was.into());
    }
    if step.step == "switch" {
        out.insert("cases".into(), json!([]));
    }
    if step.step == "try" {
        out.insert("handlers".into(), json!([]));
    }
    for (a, b) in branches {
        let none: &[Tree] = &[];
        let list = line_up(a.map_or(none, |a| &a.body), b.map_or(none, |b| &b.body));
        let body: Value = list.iter().map(|pair| write(*pair, moved, change)).collect();
        let Some(one) = b.or(a) else { continue };
        let Some((label, _)) = &one.label else {
            out.insert(one.field.into(), body);
            continue;
        };
        let mut case = json!({"label": label, "body": body});
        let word = match (a, b) {
            (Some(a), Some(b)) => (a.label.as_ref().map(|label| &label.1) != b.label.as_ref().map(|label| &label.1)).then_some("changed"),
            (Some(_), None) => Some("removed"),
            _ => Some("added"),
        };
        if let Some(word) = word {
            *change = Change::Steps;
            case["change"] = word.into();
        }
        if let (Some("changed"), Some(a)) = (word, a) {
            case["was"] = json!({"label": a.label.as_ref().map(|label| &label.0)});
        }
        if let Some(list) = out.get_mut(one.field).and_then(Value::as_array_mut) {
            list.push(case);
        }
    }
    Value::Object(out)
}
