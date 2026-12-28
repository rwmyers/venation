# How each function is checked

**Proven** means Lean has checked, for every input the theorem allows, that the function finishes, doesn't crash and gives the model's answer. **Compared** means the Rust and a Lean model get the same random inputs and must agree. **Tested** means ordinary tests.

## The model

| Rules | File in `lean/Venation/` | Theorems about them | The Rust |
| --- | --- | --- | --- |
| Whether a graph is valid | `Graph.lean` | Statement 1 | Proven, below |
| Which targets a call or link gets, and whether it's certain | `Calls.lean` | Statements 2 and 3 | Proven, below |
| Saved places, marks and renames | `Views.lean` | Statements 4 and 5 | Proven, below |
| Following a name to a class or method | `Lookup.lean` | Only that it finds what exists | Compared, below |

The statements are in `Theorems.lean`. Statement 6, no crash and no endless loop, is part of every proof about the Rust.

## The Rust in `core/`

All of it is proven. These are the theorems to read, in `verify/VenationVerify/`:

| Theorem | What it says |
| --- | --- |
| `check_spec`, in `Graph.lean` | `check` gives the same answer as the model's check: the same rule at the same place |
| `check_passes_iff_valid` | It finds no problem exactly when the graph is valid |
| `check_tells_the_truth` | When it names a problem, that entry does break that rule |
| `decide_call_spec`, in `Calls.lean` | A call gets the same targets, the same certainty and the same reason as in the model |
| `decide_link_spec` | So does a link to a class |
| `certain_call`, `certain_link` | Statement 2: when each is marked certain |
| `virtual_guess` | Statement 3: a guessed virtual call lists every override |
| `call_passes_the_check`, `targets_listed_once` | The targets it gives keep the graph check's rules for a call |
| `open_view_spec`, `save_view_spec`, `accept_rename_spec`, `suggest_renames_spec`, in `Views.lean` | The four functions for saved views give the model's answer |
| `save_keeps_places`, `rename_old_place_wins`, `rename_without_old_place`, `rename_moves_nothing_else`, `rename_forgets_the_old`, `suggestions_are_likely` | Statement 4: saved places survive |
| `new_mark`, `gone_mark`, `save_clears_marks` | Statement 5: the marks are right |

In `views.rs`, ids have to be below the count that the caller gives. If one isn't, the answer is `None`, and that's proven too. For a rename, `None` can also mean that an old id still exists or that two would end up as one.

The other functions are private, and each has a theorem named after it that ends in `_spec`. `check` looks at the order of the ids first. The rest of `graph.rs` relies on that order, so it can't be called from outside.

## The Rust in `venation/`

| File in `venation/src/` | What it does | Checked |
| --- | --- | --- |
| `json.rs` | Parses JSON, and refuses a repeated key or more than 10,000 levels | Tested |
| `file.rs` | Refuses a file with the wrong shape, and picks out what the rules need | Compared with the schema and the model, and tested on `schema/examples` |
| `check.rs` | Turns names into numbers, calls `check`, and turns the answer back into names | Compared with the model. Only the wording for people is just tested |
| `facts.rs` | Reads what the scanners report | Compared with canopy's Python, below |
| `lookup.rs` | Follows a name to a class or method | Classes and methods compared with the model. Fields, `hides`, `element` and `mentions` only through whole graphs |
| `link.rs`, `link/body.rs` | Joins the facts, asks `core/` about each call and link, and builds the bodies | Compared with canopy's Python, below |
| `graph.rs` | Writes `graph.json` in the layout Python uses | Compared with canopy's Python, below |
| `views.rs` | Turns the names in a question about a saved view into numbers, and the answer back | Tested here, and by canopy's browser tests |
| `diff.rs`, `diff/` | Compares two graphs | Tested on answers written by hand. Both graphs also come back out of the merged one, after 600 random edits too. `tools/test-diff.py` plants mistakes. Class renames are suggested by the proven rule |
| `main.rs` | The command and its exit codes | Tested, `link` on two small samples |

`wasm/` passes text between JavaScript and `views.rs`. It has the only unsafe code, and canopy's web tests cover it.

Canopy's TypeScript still decides which members of a renamed class belong together, by name, and where a new box goes. That's tested there, not proven.

Three scripts do the comparing:

- `tools/compare-check.py` compares `venation check` with the schema and the model on 20,000 altered graphs. They start from the ones in `schema/examples`, so it can miss a bug that needs something none of those has.
- `tools/compare-lookup.sh` asks `lookup.rs` and the model the same questions about 20,000 made-up programs.
- `tools/check-projects.sh` links canopy's facts of the nine pinned project versions, and the graphs have to equal Python's byte for byte. A case that none of those projects has isn't covered.

`tools/test-compare.sh` breaks `file.rs` and `lookup.rs` on purpose, and checks that the first two notice.

## What you still have to trust

- **The model.** The proofs show that the Rust follows it, not that it's what you want. That's why it's short.
- **The tools:** Lean, Charon, Aeneas and its Lean description of Rust's `Vec` and integers, and the Rust compiler.
- **The caller.** Reading files, following names and turning them into numbers happens outside `core/`. That part is compared and tested, not proven.

`lean/Audit.lean` and `verify/VenationVerify/Audit.lean` fail the build if any theorem rests on anything but Lean's three standard axioms, so a `sorry` can't slip in.

A failed proof means the Rust isn't shown to be right. It may still be right: rewriting a loop can break a proof without breaking the code.
