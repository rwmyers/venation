//! Turns the steps of one function into graph steps.

use super::{Called, Linker, Place};
use crate::facts::{Expr, Ref, Relation, Step};
use crate::graph;
use crate::lookup::{once, Reach, Value};
use std::collections::HashMap;

pub struct Body<'b, 'a> {
    linker: &'b Linker<'a>,
    /// The class the code is in.
    me: Option<usize>,
    file: &'a str,
    scopes: Vec<HashMap<&'a str, Value<'a>>>,
    /// What's known about every local variable.
    pub locals: Vec<Value<'a>>,
}

/// What a name outside any object leads to.
#[derive(Clone)]
pub enum Outside {
    Functions(Vec<usize>),
    Classes(Vec<usize>),
}

impl<'b, 'a> Body<'b, 'a> {
    pub fn new(linker: &'b Linker<'a>, me: Option<usize>, place: Place<'a>) -> Self {
        let mut params = HashMap::new();
        for param in &place.decl.params {
            if let Some(name) = param.name.as_deref().filter(|name| !name.is_empty()) {
                let value = param.r#type.as_ref().map_or(Value::Nothing, |kind| Value::Typed { kind, me });
                params.insert(name, value);
            }
        }
        Body { linker, me, file: place.file, scopes: vec![params], locals: Vec::new() }
    }

    pub fn steps(&mut self, steps: &'a [Step]) -> Vec<graph::Step> {
        self.scopes.push(HashMap::new());
        let mut out = Vec::new();
        for step in steps {
            self.step(step, &mut out);
        }
        self.scopes.pop();
        out
    }

    fn branches(&mut self, branches: &'a [(String, Vec<Step>)]) -> Vec<graph::Branch> {
        branches.iter().map(|(label, body)| graph::Branch { label: label.clone(), body: self.steps(body) }).collect()
    }

    /// Adds a step to `out`, unless nothing in it is worth showing.
    fn step(&mut self, step: &'a Step, out: &mut Vec<graph::Step>) {
        let shown = match step {
            Step::Bind { name, r#type, value } => {
                let value = match (r#type, value) {
                    (Some(kind), _) => Value::Typed { kind, me: self.me },
                    (None, Some(value)) => self.value(value),
                    (None, None) => Value::Nothing,
                };
                self.locals.push(value.clone());
                self.scopes.last_mut().expect("a body has a scope").insert(name, value);
                return;
            }
            Step::Block { body } => {
                out.extend(self.steps(body));
                return;
            }
            Step::Call { line, text, call, if_found } => {
                let called = self.call(call);
                if *if_found && called.targets.is_empty() {
                    return;
                }
                let to = called.targets.iter().map(|target| self.linker.functions[*target].id.clone()).collect();
                graph::Step::Call { line: *line, text: text.clone(), to, sure: called.sure }
            }
            Step::If { line, condition, then, otherwise } => {
                // The condition can bind names for the first branch only
                let (then, otherwise) = (self.steps(then), self.steps(otherwise));
                if then.is_empty() && otherwise.is_empty() {
                    return;
                }
                graph::Step::If { line: *line, condition: condition.clone(), then, otherwise }
            }
            Step::Loop { line, text, body } => {
                let body = self.steps(body);
                if body.is_empty() {
                    return;
                }
                graph::Step::Loop { line: *line, text: text.clone(), body }
            }
            Step::Closure { line, text, body } => {
                let body = self.steps(body);
                if body.is_empty() {
                    return;
                }
                graph::Step::Closure { line: *line, text: text.clone(), body }
            }
            Step::Switch { line, on, cases } => {
                let cases = self.branches(cases);
                if cases.iter().all(|case| case.body.is_empty()) {
                    return;
                }
                graph::Step::Switch { line: *line, on: on.clone(), cases }
            }
            Step::Try { line, body, handlers } => {
                let (body, handlers) = (self.steps(body), self.branches(handlers));
                if body.is_empty() && handlers.iter().all(|handler| handler.body.is_empty()) {
                    return;
                }
                graph::Step::Try { line: *line, body, handlers }
            }
            Step::Return { line, text } => {
                graph::Step::Return { line: *line, text: text.clone().filter(|text| !text.is_empty()) }
            }
        };
        out.push(shown);
    }

    // ---- What an expression is ----

    fn local(&self, name: &str) -> Option<&Value<'a>> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name))
    }

    /// The class the code is in, and the classes around that one.
    fn around(&self) -> impl Iterator<Item = usize> + use<'b, 'a> {
        let linker = self.linker;
        std::iter::successors(self.me, |class| linker.classes[*class].owner)
    }

    fn variable(&self, name: &'a Ref) -> Value<'a> {
        let names = &self.linker.names;
        let found = names.find(&name.candidates, &self.linker.variables, &|full| names.variables.get(full).copied());
        found.map_or(Value::Nothing, |kind| Value::Typed { kind, me: None })
    }

    fn value(&self, expr: &'a Expr) -> Value<'a> {
        let linker = self.linker;
        match expr {
            Expr::This => self.me.map_or(Value::Nothing, |me| Value::Known(vec![me])),
            Expr::Typed { r#type: kind } | Expr::New { r#type: kind } => Value::Typed { kind, me: self.me },
            Expr::Element { of } => linker.names.element(&self.value(of)),
            Expr::Name { name, full, implicit } => {
                if let Some(local) = self.local(name) {
                    return local.clone();
                }
                if *implicit {
                    if let Some(found) = self.around().find_map(|class| linker.field_named(class, name)) {
                        return found;
                    }
                }
                full.as_ref().map_or(Value::Nothing, |full| self.variable(full))
            }
            Expr::Member { of, name } => {
                let reach = linker.names.reach(&self.value(of), self.file);
                reach.classes.iter().find_map(|class| linker.field_named(*class, name)).unwrap_or_default()
            }
            Expr::Scoped { full, .. } => self.variable(full),
            Expr::Call { .. } => self.call(expr).result,
            Expr::Unknown => Value::Nothing,
        }
    }

    // ---- What a call reaches ----

    fn methods_on(&self, classes: &[usize], name: &str) -> Vec<usize> {
        once(classes.iter().flat_map(|class| self.linker.methods_named(*class, name)))
    }

    fn call(&self, expr: &'a Expr) -> Called<'a> {
        let linker = self.linker;
        let nothing = || Called::unknown(Value::Nothing);
        let func = match expr {
            Expr::New { r#type: kind } => {
                let value = Value::Typed { kind, me: self.me };
                let reach = linker.names.reach(&value, self.file);
                return Called { result: value, ..self.construct(&reach) };
            }
            Expr::Call { func } => &**func,
            _ => return nothing(),
        };
        match func {
            Expr::Member { of, name } => {
                let of = self.value(of);
                let reach = linker.names.reach(&of, self.file);
                let hidden = reach.hides.contains(&**name);
                if !hidden {
                    let found = self.methods_on(&reach.classes, name);
                    if !found.is_empty() {
                        return linker.decide(&found, &reach.classes, reach.by_ending, false);
                    }
                }
                match linker.language.library.get(name) {
                    Some(relation) if hidden || reach.classes.is_empty() => Called::unknown(match relation {
                        Relation::Same => of,
                        Relation::Element => linker.names.element(&of),
                    }),
                    _ => nothing(),
                }
            }
            Expr::Name { name, full, implicit } => {
                if self.local(name).is_some() {
                    return nothing();
                }
                if *implicit {
                    for class in self.around() {
                        let found = linker.methods_named(class, name);
                        if !found.is_empty() {
                            return linker.decide(&found, &[class], false, false);
                        }
                    }
                }
                full.as_ref().map_or_else(nothing, |full| self.free_or_new(full))
            }
            Expr::Scoped { r#type: kind, name, full, exact } => {
                let reach = linker.names.reach(&Value::Typed { kind, me: self.me }, self.file);
                let found = self.methods_on(&reach.classes, name);
                if found.is_empty() {
                    return self.free_or_new(full);
                }
                linker.decide(&found, &reach.classes, reach.by_ending, *exact)
            }
            _ => nothing(),
        }
    }

    /// A call to a function outside any class, or to a class, which makes an object.
    fn free_or_new(&self, name: &'a Ref) -> Called<'a> {
        let linker = self.linker;
        let found = linker.names.find(&name.candidates, &linker.outside, &|full| match linker.free.get(full) {
            Some(functions) => Some(Outside::Functions(functions.clone())),
            None => linker.names.classes.get(full).cloned().map(Outside::Classes),
        });
        match found {
            None => Called::unknown(Value::Nothing),
            Some(Outside::Classes(classes)) => {
                let classes = linker.names.prefer_here(classes, self.file);
                let called = self.construct(&Reach { classes: classes.clone(), ..Reach::default() });
                Called { result: Value::Known(classes), ..called }
            }
            Some(Outside::Functions(functions)) => {
                let is_here = |function: &&usize| linker.functions[**function].places.iter().any(|p| p.file == self.file);
                let here: Vec<_> = functions.iter().filter(is_here).copied().collect();
                linker.decide(if here.len() == 1 { &here } else { &functions }, &[], false, false)
            }
        }
    }

    /// The constructors that creating an object of these classes runs.
    fn construct(&self, reach: &Reach) -> Called<'a> {
        let linker = self.linker;
        let mut found = Vec::new();
        if !reach.generic {
            for class in &reach.classes {
                if let Some(name) = &linker.classes[*class].decl.constructor {
                    found.extend(linker.methods_named(*class, name));
                }
            }
        }
        if found.is_empty() {
            return Called::unknown(Value::Nothing);
        }
        linker.decide(&once(found), &reach.classes, reach.by_ending, true)
    }
}
