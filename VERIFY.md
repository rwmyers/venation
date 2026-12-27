# How each function is checked

**Proven** means Lean has checked, for every input the theorem allows, that the function finishes, doesn't crash and gives the model's answer. **Compared** means the Rust and a Lean model get the same random inputs and must agree. **Tested** means ordinary tests.

## The model

| Rules | File in `lean/Venation/` | Theorems about them | The Rust |
| --- | --- | --- | --- |
| Whether a graph is valid | `Graph.lean` | Statement 1 | Proven, below |
| Which targets a call or link gets, and whether it's certain | `Calls.lean` | Statements 2 and 3 | To be proven, milestone 4 |
| Saved places, marks and renames | `Views.lean` | Statements 4 and 5 | To be proven, milestone 5 |
| Following a name to a class or method | `Lookup.lean` | Only that it finds what exists | To be compared, milestone 4 |

The statements are in `Theorems.lean`. Statement 6, no crash and no endless loop, is part of every proof about the Rust.

## The Rust in `core/`

All of it is proven, for any input at all. The theorems are in `verify/VenationVerify/Proofs.lean`. The three about `check` are the ones to read:

| Theorem | What it says |
| --- | --- |
| `check_spec` | `check` gives the same answer as the model's check: the same rule at the same place |
| `check_passes_iff_valid` | It finds no problem exactly when the graph is valid |
| `check_tells_the_truth` | When it names a problem, that entry does break that rule |

The other functions are private, and each has a theorem named after it that ends in `_spec`. `check` looks at the order of the ids first. The rest rely on that order, so they can't be called from outside.

## The Rust in `venation/`

| File in `venation/src/` | What it does | Checked |
| --- | --- | --- |
| `json.rs` | Parses JSON, and refuses a repeated key or more than 10,000 levels | Tested |
| `file.rs` | Refuses a file with the wrong shape, and picks out what the rules need | Compared with the schema and the model, and tested on `schema/examples` |
| `check.rs` | Turns names into numbers, calls `check`, and turns the answer back into names | Compared with the model. Only the wording for people is just tested |
| `main.rs` | The command and its exit codes | Tested |

`tools/compare-check.py` does the comparing, on 20,000 altered graphs. `tools/test-compare.sh` checks that it notices mistakes. The altered graphs start from the ones in `schema/examples`, so it can miss a bug that needs something none of those has.

## What you still have to trust

- **The model.** The proofs show that the Rust follows it, not that it's what you want. That's why it's short.
- **The tools:** Lean, Charon, Aeneas and its Lean description of Rust's `Vec` and integers, and the Rust compiler.
- **The caller.** Reading the file and turning names into numbers happens outside `core/`. That part is compared and tested, not proven.

`lean/Audit.lean` and `verify/VenationVerify/Audit.lean` fail the build if any theorem rests on anything but Lean's three standard axioms, so a `sorry` can't slip in.

A failed proof means the Rust isn't shown to be right. It may still be right: rewriting a loop can break a proof without breaking the code.
