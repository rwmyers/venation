# Where things stand

- **Milestone 1, tools:** done.
- **Milestone 2, format and Lean model:** done. Russell approved the model on Dec 27, 2026.
- **Milestone 3, `venation check`:** in progress. The check in `core/src/graph.rs` is proven equal to the model. Still to do: the mistakes in `tools/test-prove.sh`, the `venation` command that reads files, its tests, and the docs. The public Python project is pip 26.2.1, commit `4a0f8bbcfc8057154d16a88632ea43389116d992`.

Known gap, left on purpose: two classes that each claim to be declared inside the other pass the check.

Still in force: nothing gets pushed, ask before any system-wide install, and canopy's Python code stays until Russell says so. Each milestone ends with a report of what passed, what didn't and what wasn't checked.
