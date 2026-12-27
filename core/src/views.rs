//! What happens to a saved view when the code changes. The model is `lean/Venation/Views.lean`.
//!
//! An id is any number below `count`. Each function answers `None` if one isn't.

use crate::calls::{is_marked, none_marked};

/// Where an item's box is. `row` stands for its position and size, which nothing here looks at.
#[derive(Clone, Copy)]
pub struct Place {
    pub item: usize,
    pub row: usize,
}

pub struct View {
    /// What matched the filters when it was saved.
    pub known: Vec<usize>,
    /// What was hidden by hand.
    pub hidden: Vec<usize>,
    pub places: Vec<Place>,
}

pub struct Opened {
    /// These match the filters now, and didn't when the view was saved.
    pub new: Vec<usize>,
    /// These were there when the view was saved, and aren't now.
    pub gone: Vec<usize>,
}

/// One rename can move several ids: the class, its members and the classes inside it.
#[derive(Clone, Copy)]
pub struct Move {
    pub old: usize,
    pub new: usize,
}

/// A gone class and a new one, with how many members each has and how many they share.
#[derive(Clone, Copy)]
pub struct Pair {
    pub old: usize,
    pub new: usize,
    pub shared: u32,
    pub before: u32,
    pub after: u32,
    /// The last part of their names is the same.
    pub same_title: bool,
}

fn all_below(ids: &Vec<usize>, count: usize) -> bool {
    let mut i: usize = 0;
    while i < ids.len() {
        if ids[i] >= count {
            return false;
        }
        i += 1;
    }
    true
}

/// Marks each of these. They have to be below `count`.
fn mark(count: usize, ids: &Vec<usize>) -> Vec<bool> {
    let mut marked = none_marked(count);
    let mut i: usize = 0;
    while i < ids.len() {
        marked[ids[i]] = true;
        i += 1;
    }
    marked
}

fn without(ids: &Vec<usize>, marked: &Vec<bool>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < ids.len() {
        if !is_marked(marked, ids[i]) {
            out.push(ids[i]);
        }
        i += 1;
    }
    out
}

/// Opens a view after a scan. `exist` is every item in the graph now, and `matching` those that
/// match the view's filters. No place changes.
pub fn open_view(count: usize, view: &View, exist: &Vec<usize>, matching: &Vec<usize>) -> Option<Opened> {
    if !all_below(&view.known, count) {
        return None;
    }
    if !all_below(exist, count) {
        return None;
    }
    if !all_below(matching, count) {
        return None;
    }
    let known = mark(count, &view.known);
    let existing = mark(count, exist);
    Some(Opened { new: without(matching, &known), gone: without(&view.known, &existing) })
}

fn places_of(places: &Vec<Place>, marked: &Vec<bool>) -> Vec<Place> {
    let mut out: Vec<Place> = Vec::new();
    let mut i: usize = 0;
    while i < places.len() {
        if is_marked(marked, places[i].item) {
            out.push(places[i]);
        }
        i += 1;
    }
    out
}

/// Saves a view again. `shown` is every item that has a box now.
pub fn save_view(count: usize, view: View, matching: Vec<usize>, shown: &Vec<usize>) -> Option<View> {
    if !all_below(shown, count) {
        return None;
    }
    let marked = mark(count, shown);
    let places = places_of(&view.places, &marked);
    Some(View { known: matching, hidden: view.hidden, places })
}

fn old_ones(moves: &Vec<Move>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < moves.len() {
        out.push(moves[i].old);
        i += 1;
    }
    out
}

fn new_ones(moves: &Vec<Move>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < moves.len() {
        out.push(moves[i].new);
        i += 1;
    }
    out
}

fn items_of(places: &Vec<Place>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < places.len() {
        out.push(places[i].item);
        i += 1;
    }
    out
}

fn any_marked(ids: &Vec<usize>, marked: &Vec<bool>) -> bool {
    let mut i: usize = 0;
    while i < ids.len() {
        if is_marked(marked, ids[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// These without repeats. They have to be below `count`.
fn once(count: usize, ids: &Vec<usize>) -> Vec<usize> {
    let mut seen = none_marked(count);
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < ids.len() {
        let id = ids[i];
        if !is_marked(&seen, id) {
            seen[id] = true;
            out.push(id);
        }
        i += 1;
    }
    out
}

/// Only ids that are gone can move, and no two can end up as one.
fn moves_ok(count: usize, exist: &Vec<usize>, old: &Vec<usize>, new: &Vec<usize>) -> bool {
    if any_marked(old, &mark(count, exist)) {
        return false;
    }
    if once(count, old).len() != old.len() {
        return false;
    }
    if once(count, new).len() != new.len() {
        return false;
    }
    !any_marked(new, &mark(count, old))
}

fn itself(count: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < count {
        out.push(i);
        i += 1;
    }
    out
}

/// Each id's new name, or itself if it doesn't move.
fn new_names(count: usize, moves: &Vec<Move>) -> Vec<usize> {
    let mut names = itself(count);
    let mut i: usize = moves.len();
    while i > 0 {
        i -= 1;
        names[moves[i].old] = moves[i].new;
    }
    names
}

fn renamed(ids: &Vec<usize>, names: &Vec<usize>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < ids.len() {
        out.push(names[ids[i]]);
        i += 1;
    }
    out
}

/// The ids that an old place is on its way to.
fn taken(moves: &Vec<Move>, placed: &Vec<bool>) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < moves.len() {
        if is_marked(placed, moves[i].old) {
            out.push(moves[i].new);
        }
        i += 1;
    }
    out
}

/// The old place wins: if the new item already had one, that one goes.
fn move_places(places: &Vec<Place>, taken: &Vec<bool>, names: &Vec<usize>) -> Vec<Place> {
    let mut out: Vec<Place> = Vec::new();
    let mut i: usize = 0;
    while i < places.len() {
        let place = places[i];
        if !is_marked(taken, place.item) {
            out.push(Place { item: names[place.item], row: place.row });
        }
        i += 1;
    }
    out
}

/// Accepts a rename. It answers `None` too if an old id still exists, or if two would end up as one.
pub fn accept_rename(count: usize, exist: &Vec<usize>, moves: &Vec<Move>, view: &View) -> Option<View> {
    let old = old_ones(moves);
    let new = new_ones(moves);
    let items = items_of(&view.places);
    if !all_below(exist, count) {
        return None;
    }
    if !all_below(&old, count) {
        return None;
    }
    if !all_below(&new, count) {
        return None;
    }
    if !all_below(&view.known, count) {
        return None;
    }
    if !all_below(&view.hidden, count) {
        return None;
    }
    if !all_below(&items, count) {
        return None;
    }
    if !moves_ok(count, exist, &old, &new) {
        return None;
    }
    let names = new_names(count, moves);
    let known = once(count, &renamed(&view.known, &names));
    let hidden = once(count, &renamed(&view.hidden, &names));
    let taken = mark(count, &taken(moves, &mark(count, &items)));
    let places = move_places(&view.places, &taken, &names);
    Some(View { known, hidden, places })
}

fn larger(a: u32, b: u32) -> u32 {
    if a < b {
        b
    } else {
        a
    }
}

/// More than half of the members match.
fn fits(pair: &Pair) -> bool {
    (larger(pair.before, pair.after) as u64) < 2 * (pair.shared as u64)
}

/// Whether to suggest `a` before `b`: the larger share, then the same title, then more shared
/// members. Ids settle a tie.
fn comes_first(a: &Pair, b: &Pair) -> bool {
    // Two shares compared without dividing
    let of_a = (a.shared as u64) * (larger(b.before, b.after) as u64);
    let of_b = (b.shared as u64) * (larger(a.before, a.after) as u64);
    if of_a != of_b {
        of_b < of_a
    } else if a.same_title != b.same_title {
        a.same_title
    } else if a.shared != b.shared {
        b.shared < a.shared
    } else if a.old != b.old {
        a.old < b.old
    } else {
        a.new <= b.new
    }
}

fn likely(pairs: &Vec<Pair>) -> Vec<Pair> {
    let mut out: Vec<Pair> = Vec::new();
    let mut i: usize = 0;
    while i < pairs.len() {
        if fits(&pairs[i]) {
            out.push(pairs[i]);
        }
        i += 1;
    }
    out
}

/// Adds the pairs from `start` on.
fn append(first: Vec<Pair>, second: &Vec<Pair>, start: usize) -> Vec<Pair> {
    let mut out = first;
    let mut i: usize = start;
    while i < second.len() {
        out.push(second[i]);
        i += 1;
    }
    out
}

/// Joins two sorted lists into one.
fn merge(a: &Vec<Pair>, b: &Vec<Pair>) -> Vec<Pair> {
    let mut out: Vec<Pair> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < a.len() && j < b.len() {
        if comes_first(&a[i], &b[j]) {
            out.push(a[i]);
            i += 1;
        } else {
            out.push(b[j]);
            j += 1;
        }
    }
    // One of these two has nothing left
    append(append(out, a, i), b, j)
}

/// The `size` pairs from `start` on, sorted.
fn sorted(pairs: &Vec<Pair>, start: usize, size: usize) -> Vec<Pair> {
    if size == 0 {
        Vec::new()
    } else if size == 1 {
        let mut out: Vec<Pair> = Vec::new();
        out.push(pairs[start]);
        out
    } else {
        let right = size / 2;
        let left = size - right;
        merge(&sorted(pairs, start, left), &sorted(pairs, start + left, right))
    }
}

/// Whether one of these already has either class.
fn has_either(chosen: &Vec<Pair>, pair: &Pair) -> bool {
    let mut i: usize = 0;
    while i < chosen.len() {
        if chosen[i].old == pair.old {
            return true;
        }
        if chosen[i].new == pair.new {
            return true;
        }
        i += 1;
    }
    false
}

/// Goes down the list and takes each pair whose two classes are both still free.
fn take_free(pairs: &Vec<Pair>) -> Vec<Pair> {
    let mut chosen: Vec<Pair> = Vec::new();
    let mut i: usize = 0;
    while i < pairs.len() {
        if !has_either(&chosen, &pairs[i]) {
            chosen.push(pairs[i]);
        }
        i += 1;
    }
    chosen
}

/// Which renames to suggest, best first. No class is in two of them.
pub fn suggest_renames(pairs: &Vec<Pair>) -> Vec<Pair> {
    let likely = likely(pairs);
    take_free(&sorted(&likely, 0, likely.len()))
}
