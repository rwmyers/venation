# venation

A graph of a codebase: its classes, functions and fields, and what calls or uses what. Scanners send venation facts. It links them, checks the result and writes `graph.json`. It knows nothing about any one language, parsing or drawing. [Canopy](../canopy) is the first program to use it.

The rules that matter are proven in Lean. [docs/spec.md](docs/spec.md) is the full plan, copied from the [Claude Doc](https://claude.ai/artifact/HB3sdW5yvZQzmXb4BhZmsZ) on Dec 27, 2026. Its three open questions were settled that day as it suggests: the name is venation, the three rules are proven first, and work stops after milestone 2 so the Lean model can be read.

So far it's milestone 1: the tools, and a small proven core.

## Layout

- `core/` is the Rust that's proven. It has no dependencies and sees only numbers and lists.
- `lean/` is the model: what the Rust has to do, written to be read. It uses only Lean itself, not Mathlib.
- `verify/` has `Rust.lean`, which Aeneas makes from `core/`, and the proofs that it follows the model.
- `VERIFY.md` says how each function is checked.
- `tools/` fetches the proof tools and tests the proof command.

## Run it

Rust is enough to use the code:

```bash
cd core && cargo test
```

To check the proofs, you also need Linux on x86-64, rustup, curl, git and 13 GB. Everything goes into `.tools/` in this folder. Delete that folder to remove it.

```bash
tools/setup.sh        # once
./prove               # translates core/ and checks every proof
tools/test-prove.sh   # breaks copies of core/ and checks that ./prove notices
```

`tools/versions.sh` pins Aeneas, Charon and Rust, and `verify/lake-manifest.json` pins Mathlib.
