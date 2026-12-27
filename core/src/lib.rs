//! The part of venation that Lean checks. It follows the model in `lean/Venation/`.
//!
//! Names never reach this code. The caller sorts them and passes each one's number.
//! To keep it translatable: safe Rust, `while` loops over `Vec`s, and any inner loop
//! that returns early in a function of its own.

#![forbid(unsafe_code)]

pub mod calls;
pub mod graph;
pub mod views;
