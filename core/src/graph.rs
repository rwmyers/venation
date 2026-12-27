//! Whether a graph is valid. The model is `lean/Venation/Graph.lean`, and the rules are in
//! `FORMAT.md`.

/// The number of an item or a file.
pub type Id = u32;

#[derive(Clone, Copy)]
pub enum Kind {
    Class,
    Field,
    Method,
    Function,
}

#[derive(Clone, Copy)]
pub enum Certainty {
    Certain,
    Guessed,
    Unknown,
}

#[derive(Clone, Copy)]
pub enum LinkKind {
    Inherits,
    Implements,
    Uses,
}

pub struct Item {
    pub id: Id,
    pub kind: Kind,
    /// The class it's declared in.
    pub owner: Option<Id>,
    /// The project types that its own type, its parameters and its result name.
    pub types: Vec<Id>,
    /// The file of each place it appears.
    pub files: Vec<Id>,
}

pub struct Link {
    pub kind: LinkKind,
    pub source: Id,
    /// Nothing for a type outside the project.
    pub target: Option<Id>,
    pub via: Option<Id>,
    pub certainty: Certainty,
    /// Whether the file gives a reason.
    pub reason: bool,
}

pub struct Call {
    pub targets: Vec<Id>,
    pub certainty: Certainty,
    pub reason: bool,
}

/// The calls in one function or method, in order.
pub struct Body {
    pub owner: Id,
    pub calls: Vec<Call>,
}

pub struct Graph {
    /// The listed files.
    pub files: Vec<Id>,
    /// In the order of their ids.
    pub items: Vec<Item>,
    pub links: Vec<Link>,
    pub bodies: Vec<Body>,
}

pub enum Rule {
    RepeatedId,
    OwnerNotAClass,
    OwnerIsItself,
    TypeNotAClass,
    FileNotListed,
    SourceWrong,
    TargetNotAClass,
    ViaNotAField,
    ViaOfAnotherClass,
    BodyWithoutFunction,
    CallTargetWrong,
    CertainNotOne,
    GuessedWithoutTarget,
    GuessedWithoutReason,
    UnknownWithTarget,
}

/// A position in one of the graph's lists.
pub enum Spot {
    Item(usize),
    Link(usize),
    Body(usize),
    /// The body, then the call in it.
    Call(usize, usize),
}

pub struct Problem {
    pub rule: Rule,
    pub spot: Spot,
}

/// The first item whose id isn't greater than the one before it.
fn first_out_of_order(items: &Vec<Item>) -> Option<usize> {
    let mut i: usize = 1;
    while i < items.len() {
        if items[i - 1].id >= items[i].id {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Where the item with this id is, by binary search. The items must be in order.
fn find_item(items: &Vec<Item>, id: Id) -> Option<usize> {
    let mut low: usize = 0;
    let mut high: usize = items.len();
    while low < high {
        let middle = low + (high - low) / 2;
        let found = items[middle].id;
        if found == id {
            return Some(middle);
        }
        if found < id {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    None
}

fn is_class(items: &Vec<Item>, id: Id) -> bool {
    match find_item(items, id) {
        None => false,
        Some(i) => match items[i].kind {
            Kind::Class => true,
            _ => false,
        },
    }
}

fn is_field(items: &Vec<Item>, id: Id) -> bool {
    match find_item(items, id) {
        None => false,
        Some(i) => match items[i].kind {
            Kind::Field => true,
            _ => false,
        },
    }
}

/// A function or method.
fn is_callable(items: &Vec<Item>, id: Id) -> bool {
    match find_item(items, id) {
        None => false,
        Some(i) => match items[i].kind {
            Kind::Method => true,
            Kind::Function => true,
            _ => false,
        },
    }
}

fn is_class_or_function(items: &Vec<Item>, id: Id) -> bool {
    match find_item(items, id) {
        None => false,
        Some(i) => match items[i].kind {
            Kind::Class => true,
            Kind::Function => true,
            _ => false,
        },
    }
}

/// Whether `field` is a field that's declared in `owner`.
fn is_field_of(items: &Vec<Item>, owner: Id, field: Id) -> bool {
    match find_item(items, field) {
        None => false,
        Some(i) => match items[i].kind {
            Kind::Field => match items[i].owner {
                None => false,
                Some(o) => o == owner,
            },
            _ => false,
        },
    }
}

fn all_classes(items: &Vec<Item>, ids: &Vec<Id>) -> bool {
    let mut i: usize = 0;
    while i < ids.len() {
        if !is_class(items, ids[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn all_callable(items: &Vec<Item>, ids: &Vec<Id>) -> bool {
    let mut i: usize = 0;
    while i < ids.len() {
        if !is_callable(items, ids[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn is_listed(files: &Vec<Id>, file: Id) -> bool {
    let mut i: usize = 0;
    while i < files.len() {
        if files[i] == file {
            return true;
        }
        i += 1;
    }
    false
}

fn all_listed(files: &Vec<Id>, wanted: &Vec<Id>) -> bool {
    let mut i: usize = 0;
    while i < wanted.len() {
        if !is_listed(files, wanted[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn certainty_problem(certainty: &Certainty, targets: usize, reason: bool) -> Option<Rule> {
    match certainty {
        Certainty::Certain => {
            if targets == 1 {
                None
            } else {
                Some(Rule::CertainNotOne)
            }
        }
        Certainty::Guessed => {
            if targets == 0 {
                Some(Rule::GuessedWithoutTarget)
            } else if reason {
                None
            } else {
                Some(Rule::GuessedWithoutReason)
            }
        }
        Certainty::Unknown => {
            if targets == 0 {
                None
            } else {
                Some(Rule::UnknownWithTarget)
            }
        }
    }
}

fn owner_problem(items: &Vec<Item>, item: &Item) -> Option<Rule> {
    match item.owner {
        None => None,
        Some(owner) => {
            if !is_class(items, owner) {
                Some(Rule::OwnerNotAClass)
            } else if owner == item.id {
                Some(Rule::OwnerIsItself)
            } else {
                None
            }
        }
    }
}

fn item_problem(g: &Graph, item: &Item) -> Option<Rule> {
    match owner_problem(&g.items, item) {
        Some(rule) => Some(rule),
        None => {
            if !all_classes(&g.items, &item.types) {
                Some(Rule::TypeNotAClass)
            } else if !all_listed(&g.files, &item.files) {
                Some(Rule::FileNotListed)
            } else {
                None
            }
        }
    }
}

/// Only `uses` can start at a function.
fn source_ok(items: &Vec<Item>, link: &Link) -> bool {
    match link.kind {
        LinkKind::Inherits => is_class(items, link.source),
        LinkKind::Implements => is_class(items, link.source),
        LinkKind::Uses => is_class_or_function(items, link.source),
    }
}

fn target_ok(items: &Vec<Item>, link: &Link) -> bool {
    match link.target {
        None => true,
        Some(target) => is_class(items, target),
    }
}

fn via_problem(items: &Vec<Item>, link: &Link) -> Option<Rule> {
    match link.via {
        None => None,
        Some(via) => {
            if !is_field(items, via) {
                Some(Rule::ViaNotAField)
            } else if !is_field_of(items, link.source, via) {
                Some(Rule::ViaOfAnotherClass)
            } else {
                None
            }
        }
    }
}

fn link_problem(items: &Vec<Item>, link: &Link) -> Option<Rule> {
    if !source_ok(items, link) {
        return Some(Rule::SourceWrong);
    }
    if !target_ok(items, link) {
        return Some(Rule::TargetNotAClass);
    }
    match via_problem(items, link) {
        Some(rule) => Some(rule),
        None => {
            let targets: usize = match link.target {
                None => 0,
                Some(_) => 1,
            };
            certainty_problem(&link.certainty, targets, link.reason)
        }
    }
}

fn call_problem(items: &Vec<Item>, call: &Call) -> Option<Rule> {
    if !all_callable(items, &call.targets) {
        return Some(Rule::CallTargetWrong);
    }
    certainty_problem(&call.certainty, call.targets.len(), call.reason)
}

fn first_item_problem(g: &Graph) -> Option<Problem> {
    let mut i: usize = 0;
    while i < g.items.len() {
        match item_problem(g, &g.items[i]) {
            Some(rule) => return Some(Problem { rule, spot: Spot::Item(i) }),
            None => i += 1,
        }
    }
    None
}

fn first_link_problem(items: &Vec<Item>, links: &Vec<Link>) -> Option<Problem> {
    let mut i: usize = 0;
    while i < links.len() {
        match link_problem(items, &links[i]) {
            Some(rule) => return Some(Problem { rule, spot: Spot::Link(i) }),
            None => i += 1,
        }
    }
    None
}

/// The first problem among the calls of the body at position `body`.
fn first_call_problem(items: &Vec<Item>, calls: &Vec<Call>, body: usize) -> Option<Problem> {
    let mut i: usize = 0;
    while i < calls.len() {
        match call_problem(items, &calls[i]) {
            Some(rule) => return Some(Problem { rule, spot: Spot::Call(body, i) }),
            None => i += 1,
        }
    }
    None
}

fn body_problem(items: &Vec<Item>, body: &Body, position: usize) -> Option<Problem> {
    if is_callable(items, body.owner) {
        first_call_problem(items, &body.calls, position)
    } else {
        Some(Problem { rule: Rule::BodyWithoutFunction, spot: Spot::Body(position) })
    }
}

fn first_body_problem(items: &Vec<Item>, bodies: &Vec<Body>) -> Option<Problem> {
    let mut i: usize = 0;
    while i < bodies.len() {
        match body_problem(items, &bodies[i], i) {
            Some(problem) => return Some(problem),
            None => i += 1,
        }
    }
    None
}

/// The first problem in a graph, or nothing if it's valid. It takes any input: if the items
/// aren't in order, that's the problem it gives.
pub fn check(g: &Graph) -> Option<Problem> {
    if let Some(i) = first_out_of_order(&g.items) {
        return Some(Problem { rule: Rule::RepeatedId, spot: Spot::Item(i) });
    }
    if let Some(problem) = first_item_problem(g) {
        return Some(problem);
    }
    if let Some(problem) = first_link_problem(&g.items, &g.links) {
        return Some(problem);
    }
    first_body_problem(&g.items, &g.bodies)
}
