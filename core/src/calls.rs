//! Which targets a call gets, and whether that's certain. The model is `lean/Venation/Calls.lean`.
//!
//! A class or function is its position in the program's list.

use crate::graph::Certainty;

pub struct Class {
    /// The project classes it inherits from or implements.
    pub bases: Vec<usize>,
}

/// A method, or a function outside any class.
pub struct Function {
    pub owner: Option<usize>,
    pub name: usize,
    /// How many parameters it has.
    pub params: usize,
    /// What else tells it from another method, such as C++'s `const`.
    pub suffix: usize,
    /// Whether the code says it's virtual.
    pub is_virtual: bool,
    pub is_static: bool,
}

pub struct Program {
    pub classes: Vec<Class>,
    pub functions: Vec<Function>,
    /// In C++, a method that overrides a virtual one is virtual too, without saying so.
    pub overriding_makes_virtual: bool,
}

/// What the name lookup found for one call.
pub struct Found {
    /// The functions the name led to.
    pub functions: Vec<usize>,
    /// The classes that the thing it's called on can be.
    pub receivers: Vec<usize>,
    /// The code names one exact method, so no other can run.
    pub exact: bool,
    /// Only the end of a full name matched, not all of it.
    pub by_ending: bool,
}

/// Why it's a guess.
#[derive(Clone, Copy)]
pub enum Reason {
    Virtual,
    Several,
    Ending,
    Generic,
}

pub struct Answer {
    /// Those the name led to come first, then those that may run instead.
    pub targets: Vec<usize>,
    pub certainty: Certainty,
    pub reason: Option<Reason>,
}

fn contains(list: &Vec<usize>, wanted: usize) -> bool {
    let mut i: usize = 0;
    while i < list.len() {
        if list[i] == wanted {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether one of these is `top`, or a class that's marked.
fn leads_to(bases: &Vec<usize>, top: usize, marked: &Vec<bool>) -> bool {
    let mut i: usize = 0;
    while i < bases.len() {
        let base = bases[i];
        if base == top {
            return true;
        }
        if base < marked.len() {
            if marked[base] {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Marks classes that have a base that's `top` or marked, in one pass. Says whether it marked any.
fn mark_more(classes: &Vec<Class>, top: usize, marked: &mut Vec<bool>) -> bool {
    let mut more = false;
    let mut i: usize = 0;
    while i < classes.len() && i < marked.len() {
        if !marked[i] {
            if leads_to(&classes[i].bases, top, marked) {
                marked[i] = true;
                more = true;
            }
        }
        i += 1;
    }
    more
}

pub(crate) fn none_marked(count: usize) -> Vec<bool> {
    let mut marked: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < count {
        marked.push(false);
        i += 1;
    }
    marked
}

/// Marks every class that inherits from `top`, directly or through others. In broken code,
/// where classes can inherit from each other in a circle, that can include `top` itself.
fn mark_below(classes: &Vec<Class>, top: usize) -> Vec<bool> {
    let mut marked = none_marked(classes.len());
    let mut more = true;
    while more {
        more = mark_more(classes, top, &mut marked);
    }
    marked
}

pub(crate) fn is_marked(marked: &Vec<bool>, class: usize) -> bool {
    if class < marked.len() {
        marked[class]
    } else {
        false
    }
}

/// Whether the function is in a class below `top`.
fn is_below(classes: &Vec<Class>, function: &Function, top: usize) -> bool {
    match function.owner {
        None => false,
        Some(owner) => {
            if owner == top {
                false
            } else {
                let marked = mark_below(classes, top);
                is_marked(&marked, owner)
            }
        }
    }
}

/// Whether the function is in a class below any of these.
fn is_below_any(classes: &Vec<Class>, function: &Function, tops: &Vec<usize>) -> bool {
    let mut i: usize = 0;
    while i < tops.len() {
        if is_below(classes, function, tops[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a call to `base` runs `f` instead, if `f` is in a subclass.
fn overrides(f: &Function, base: &Function) -> bool {
    f.name == base.name && f.params == base.params && f.suffix == base.suffix
}

/// Whether the function overrides one that the code says is virtual.
fn overrides_virtual(p: &Program, f: &Function) -> bool {
    let mut i: usize = 0;
    while i < p.functions.len() {
        let base = &p.functions[i];
        if base.is_virtual {
            if overrides(f, base) {
                if let Some(top) = base.owner {
                    if is_below(&p.classes, f, top) {
                        return true;
                    }
                }
            }
        }
        i += 1;
    }
    false
}

/// Whether another method may run instead of this one.
pub fn is_virtual(p: &Program, f: &Function) -> bool {
    if f.is_virtual {
        true
    } else if p.overriding_makes_virtual {
        if f.is_static {
            false
        } else {
            overrides_virtual(p, f)
        }
    } else {
        false
    }
}

/// The functions the name led to, in the program's order.
fn named(p: &Program, found: &Found) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < p.functions.len() {
        if contains(&found.functions, i) {
            out.push(i);
        }
        i += 1;
    }
    out
}

fn any_virtual(p: &Program, functions: &Vec<usize>) -> bool {
    let mut i: usize = 0;
    while i < functions.len() {
        if functions[i] < p.functions.len() {
            if is_virtual(p, &p.functions[functions[i]]) {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn overrides_any(p: &Program, f: &Function, bases: &Vec<usize>) -> bool {
    let mut i: usize = 0;
    while i < bases.len() {
        if bases[i] < p.functions.len() {
            if overrides(f, &p.functions[bases[i]]) {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Whether the function at this position may run instead of those the name led to.
fn runs_instead(p: &Program, found: &Found, direct: &Vec<usize>, position: usize) -> bool {
    if contains(&found.functions, position) {
        return false;
    }
    let f = &p.functions[position];
    if overrides_any(p, f, direct) {
        is_below_any(&p.classes, f, &found.receivers)
    } else {
        false
    }
}

/// `direct`, and then the methods in subclasses that may run instead.
fn with_instead(p: &Program, found: &Found, direct: Vec<usize>) -> Vec<usize> {
    let mut instead: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < p.functions.len() {
        if runs_instead(p, found, &direct, i) {
            instead.push(i);
        }
        i += 1;
    }
    join(direct, &instead)
}

fn join(first: Vec<usize>, second: &Vec<usize>) -> Vec<usize> {
    let mut out = first;
    let mut i: usize = 0;
    while i < second.len() {
        out.push(second[i]);
        i += 1;
    }
    out
}

pub fn decide_call(p: &Program, found: &Found) -> Answer {
    let direct = named(p, found);
    if direct.len() == 0 {
        return Answer { targets: direct, certainty: Certainty::Unknown, reason: None };
    }
    if !found.exact {
        if any_virtual(p, &direct) {
            let targets = with_instead(p, found, direct);
            return Answer { targets, certainty: Certainty::Guessed, reason: Some(Reason::Virtual) };
        }
    }
    if direct.len() > 1 {
        Answer { targets: direct, certainty: Certainty::Guessed, reason: Some(Reason::Several) }
    } else if found.by_ending {
        Answer { targets: direct, certainty: Certainty::Guessed, reason: Some(Reason::Ending) }
    } else {
        Answer { targets: direct, certainty: Certainty::Certain, reason: None }
    }
}

/// How sure the links to these classes are.
pub fn decide_link(classes: usize, generic: bool, by_ending: bool) -> (Certainty, Option<Reason>) {
    if classes == 0 {
        (Certainty::Unknown, None)
    } else if generic {
        (Certainty::Guessed, Some(Reason::Generic))
    } else if classes > 1 {
        (Certainty::Guessed, Some(Reason::Several))
    } else if by_ending {
        (Certainty::Guessed, Some(Reason::Ending))
    } else {
        (Certainty::Certain, None)
    }
}
