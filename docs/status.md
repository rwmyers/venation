# Where things stand

- **Milestone 1, tools:** done.
- **Milestone 2, format and Lean model:** done. Russell approved the model on Dec 27, 2026.
- **Milestone 3, `venation check`:** done on Dec 27, 2026. It's proven equal to the model. It accepts canopy's graphs of all nine pinned project versions, and names the right rule for all 15 broken examples. The public Python project is pip 26.2.1, all of it, at `4a0f8bb`.
- **Milestone 4, linking in Rust:** `venation link` makes the same graph as canopy's Python, byte for byte, for all nine pinned project versions. Statements 2 and 3 are proven about the Rust. Name lookup agrees with the Lean model on 20,000 made-up programs, and canopy's 18,141 recorded answers about pip agree with it too.
- **Milestone 5, saved views:** canopy's web UI runs the Rust rules as WebAssembly. Statements 4 and 5 are proven about the Rust. All of canopy's tests pass, and so does a new one for a rename with an inner class, which failed on the old code. On 2,400 made-up views of the samples, the old code gave the same marks and suggestions. It differed after a rename only where the new class now keeps its place because the old one had none.
- **Milestone 6, C++ and Rust scanners:** they're in canopy's `rust/` folder, because venation knows nothing about languages. For the C++ and Rust samples at both tags, InfiniTime and ripgrep, the graph is the same as Python's, byte for byte. InfiniTime also has 30 Python files, and their facts still come from Python. Both scanners also found the same in 30,000 altered source files and 3,600 made-up folders. Two Python bugs came up and are fixed there: a Rust function called `new`, or deeply nested code such as a long `else if`, made the whole scan crash.
- **Milestone 7, the Python scanner, server, chat tools and commands:** next.

Known gap, left on purpose: two classes that each claim to be declared inside the other pass the check.

Not checked so far: the parts of name lookup that the model leaves out, which are `hides`, `element`, `mentions` and field lookup, are only checked through whole graphs. Which members of a renamed class belong together is still decided in canopy's TypeScript, and only tested.

Still in force: nothing gets pushed, ask before any system-wide install, and canopy's Python code stays until Russell says so. Each milestone ends with a report of what passed, what didn't and what wasn't checked.
