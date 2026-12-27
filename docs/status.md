# Where things stand

- **Milestone 1, tools:** done.
- **Milestone 2, format and Lean model:** done. Russell approved the model on Dec 27, 2026.
- **Milestone 3, `venation check`:** done on Dec 27, 2026. It's proven equal to the model. It accepts canopy's graphs of all nine pinned project versions, and names the right rule for all 15 broken examples. The public Python project is pip 26.2.1, all of it, at `4a0f8bb`.
- **Milestone 4, linking in Rust:** `venation link` makes the same graph as canopy's Python, byte for byte, for all nine pinned project versions. Statements 2 and 3 are proven about the Rust. Name lookup agrees with the Lean model on 20,000 made-up programs, and canopy's 18,141 recorded answers about pip agree with it too.
- **Milestone 5, saved views:** next.

Known gap, left on purpose: two classes that each claim to be declared inside the other pass the check.

Not checked so far: the saved-view rules against canopy. The parts of name lookup that the model leaves out, which are `hides`, `element`, `mentions` and field lookup, are only checked through whole graphs.

Still in force: nothing gets pushed, ask before any system-wide install, and canopy's Python code stays until Russell says so. Each milestone ends with a report of what passed, what didn't and what wasn't checked.
