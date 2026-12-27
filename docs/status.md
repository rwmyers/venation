# Where things stand

- **Milestone 1, tools:** done.
- **Milestone 2, format and Lean model:** done. Russell approved the model on Dec 27, 2026.
- **Milestone 3, `venation check`:** in progress. `core/src/graph.rs` is written and translates to Lean, but nothing about it is proven yet, and `verify/` still holds milestone 1's trial, so `./prove` fails until that's replaced. The public Python project is pip 26.2.1, commit `4a0f8bbcfc8057154d16a88632ea43389116d992`.

Known gap, left on purpose: two classes that each claim to be declared inside the other pass the check.

Still in force: nothing gets pushed, ask before any system-wide install, and canopy's Python code stays until Russell says so. Each milestone ends with a report of what passed, what didn't and what wasn't checked.
