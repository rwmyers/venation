//! Makes and reads graph files. The rules that matter are in `core/`, which is proven. This crate
//! turns names into the numbers that `core/` works on, and its answers back into names.

#![forbid(unsafe_code)]

pub mod check;
pub mod diff;
pub mod facts;
mod file;
pub mod graph;
mod json;
pub mod link;
pub mod lookup;
pub mod views;

/// Reads the facts that a scanner saved, links them, and gives the graph file's text.
pub fn link_facts(text: &[u8]) -> Result<String, String> {
    json::deep(text, |text| Ok(link::link(&json::typed(text)?)?.text()))
}
