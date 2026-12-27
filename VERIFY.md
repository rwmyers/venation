# How each function is checked

**Proven** means Lean has checked, for every input the theorem allows, that the function finishes, doesn't crash and gives the model's answer. **Compared** means the Rust and a Lean model get the same random inputs and must agree. **Tested** means ordinary tests.

## The model

| Rules | File in `lean/Venation/` | Theorems about them | The Rust will be |
| --- | --- | --- | --- |
| Whether a graph is valid | `Graph.lean` | Statement 1 | Proven, milestone 3 |
| Which targets a call or link gets, and whether it's certain | `Calls.lean` | Statements 2 and 3 | Proven, milestone 4 |
| Saved places, marks and renames | `Views.lean` | Statements 4 and 5 | Proven, milestone 5 |
| Following a name to a class or method | `Lookup.lean` | Only that it finds what exists | Compared, milestone 4 |

The statements are in `Theorems.lean`. Statement 6, no crash and no endless loop, is part of every proof about the Rust.

## The Rust so far

This is the trial from milestone 1. It follows `verify/VenationVerify/Trial.lean`, not the model above, and milestone 3 replaces both.

| Function in `core/` | Checked | Theorem in `verify/` | What has to be true first |
| --- | --- | --- | --- |
| `ids_in_order` | Proven | `ids_in_order_spec` | Nothing |
| `has_id` | Proven | `has_id_spec` | Ids are in order |
| `link_ok` | Proven | `link_ok_spec` | Ids are in order |
| `first_broken_link` | Proven | `first_broken_link_spec` | Ids are in order |
| `check` | Proven | `check_spec`, `check_accepts_exactly_valid` | Nothing |
| `keep_places` | Proven | `keep_places_spec` | Nothing |

`check` and `keep_places` look at the order of the ids themselves, so a caller can't get it wrong. The middle three are public only so that they can be tested. Call `check` instead.

## What you still have to trust

- **The model.** The proofs show that the Rust follows it, not that it's what you want. That's why it's short.
- **The tools:** Lean, Charon, Aeneas and its Lean description of Rust's `Vec` and integers, and the Rust compiler.
- **The caller.** Turning names into numbers, and `row` into a position and size, happens outside `core/`.

`lean/Audit.lean` and `verify/VenationVerify/Audit.lean` fail the build if any theorem rests on anything but Lean's three standard axioms, so a `sorry` can't slip in.

A failed proof means the Rust isn't shown to be right. It may still be right: rewriting a loop can break a proof without breaking the code.
