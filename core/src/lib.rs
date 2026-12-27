//! The part of venation that Lean checks.
//!
//! Names never reach this code. The caller sorts them and passes each one's number.
//! To keep it translatable: safe Rust, `while` loops over `Vec`s, and any inner loop
//! that returns early in a function of its own.

#![forbid(unsafe_code)]

/// An item's number.
pub type Id = u32;

/// An arrow between two items.
pub struct Link {
    pub source: Id,
    pub target: Id,
}

/// Where a saved box is. `row` is the caller's own number for the position and size,
/// which this code hands back untouched.
pub struct Place {
    pub item: Id,
    pub row: u32,
}

/// What `check` found.
pub enum Verdict {
    Valid,
    /// An id is repeated or out of order.
    IdsNotInOrder,
    /// The first link, by position, with an end that doesn't exist.
    BrokenLink(usize),
}

/// Whether every id is greater than the one before it, so none is there twice.
pub fn ids_in_order(ids: &Vec<Id>) -> bool {
    let mut i: usize = 1;
    while i < ids.len() {
        if ids[i - 1] >= ids[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `id` is in `ids`, by binary search. `ids` must be in order.
pub fn has_id(ids: &Vec<Id>, id: Id) -> bool {
    let mut low: usize = 0;
    let mut high: usize = ids.len();
    while low < high {
        let middle = low + (high - low) / 2;
        let found = ids[middle];
        if found == id {
            return true;
        }
        if found < id {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    false
}

/// Whether both ends of a link exist. `ids` must be in order.
pub fn link_ok(ids: &Vec<Id>, link: &Link) -> bool {
    has_id(ids, link.source) && has_id(ids, link.target)
}

/// The position of the first link with a missing end. `ids` must be in order.
pub fn first_broken_link(ids: &Vec<Id>, links: &Vec<Link>) -> Option<usize> {
    let mut i: usize = 0;
    while i < links.len() {
        if !link_ok(ids, &links[i]) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The whole check. It takes any input, sorted or not.
pub fn check(ids: &Vec<Id>, links: &Vec<Link>) -> Verdict {
    if !ids_in_order(ids) {
        return Verdict::IdsNotInOrder;
    }
    match first_broken_link(ids, links) {
        Some(i) => Verdict::BrokenLink(i),
        None => Verdict::Valid,
    }
}

/// The saved places whose item still exists, in the order they came.
/// `None` if `ids` isn't in order.
pub fn keep_places(ids: &Vec<Id>, places: &Vec<Place>) -> Option<Vec<Place>> {
    if !ids_in_order(ids) {
        return None;
    }
    let mut kept: Vec<Place> = Vec::new();
    let mut i: usize = 0;
    while i < places.len() {
        let item = places[i].item;
        if has_id(ids, item) {
            let row = places[i].row;
            kept.push(Place { item, row });
        }
        i += 1;
    }
    Some(kept)
}
