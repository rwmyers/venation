//! Reads graph files. The rules are in `core/`, which is proven. This crate turns a file into
//! the numbers that `core/` works on, and its answers back into names.

#![forbid(unsafe_code)]

pub mod check;
mod file;
mod json;
