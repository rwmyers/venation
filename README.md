# venation

A graph of a codebase: its classes, functions and fields, and what calls or uses what. Scanners send venation facts. It links them, checks the result and writes `graph.json`. It knows nothing about any one language, parsing or drawing. [Canopy](../canopy) is the first program to use it.

The rules that matter are proven in Lean. [docs/spec.md](docs/spec.md) is the full plan, copied from the [Claude Doc](https://claude.ai/artifact/HB3sdW5yvZQzmXb4BhZmsZ) on Dec 27, 2026, with later decisions added. Its three open questions were settled that day as it suggests: the name is venation, the three rules are proven first, and work stops after milestone 2 so the Lean model can be read.

It can check a graph file, and make one from the facts canopy's scanners find. Canopy names a tag of this repo, such as `v0.2.0`, so a change here reaches it only when it names a newer one. Canopy's web UI uses the rules for saved views. [docs/status.md](docs/status.md) says where things stand.

## Check a graph

```bash
cargo run --release --manifest-path venation/Cargo.toml -- check graph.json
```

It prints `ok`, or the first rule that's broken and where. `FORMAT.md` lists the rules. It exits with 0 if all files are ok, 1 if one breaks a rule, and 2 if one can't be read.

## Make a graph from facts

```bash
~/src/canopy/.venv/bin/python tools/save-facts.py ~/some/code facts.json
cargo run --release --manifest-path venation/Cargo.toml -- link facts.json > graph.json
```

The first line runs canopy's scanners and saves what they found. The second links it, and gives the same graph as canopy's Python.

## Compare two graphs

```bash
cargo run --release --manifest-path venation/Cargo.toml -- diff old.json new.json
```

It prints both as one graph, with what changed marked. [DIFF.md](DIFF.md) describes it. This part is tested, not proven. `canopy diff` draws it.

## Read the model

The proofs show that code follows the model, so the model is the part to read. In `lean/Venation/`:

1. `Graph.lean`: which graphs are valid, and what the check answers.
2. `Calls.lean`: which targets a call gets, and whether it's certain.
3. `Views.lean`: saved places, new and gone marks, and renames.
4. `Lookup.lean`: how a name leads to a class. This one gets compared with the Rust, not proven.
5. `Theorems.lean`: what follows from the rules, by the numbers in the spec.

You can skip `Proofs/`. Lean checks it.

## Layout

- `FORMAT.md` describes the graph file, `schema/` has its JSON Schema, and `schema/examples/` has good and broken graphs.
- `DIFF.md` describes the comparison of two graphs.
- `lean/` is the model. It uses only Lean itself, not Mathlib.
- `core/` is the Rust that's proven. It has no dependencies and sees only numbers and lists.
- `venation/` links facts, reads, writes and compares graph files, and has the command.
- `wasm/` makes the saved-view rules into WebAssembly for a web page.
- `verify/` has `Rust.lean`, which Aeneas makes from `core/`, and the proofs about it.
- `VERIFY.md` says how each part is checked.
- `tools/` fetches the proof tools, and has the checks below.

## Run it

Rust is enough to use the code:

```bash
cd venation && cargo test
```

To check the proofs, you also need Linux on x86-64, rustup, curl, git and 13 GB. Everything goes into `.tools/` in this folder. Delete that folder to remove it.

```bash
tools/setup.sh        # once
./prove                 # translates core/ and checks every proof
tools/test-prove.sh     # breaks copies of core/ and checks that ./prove notices
tools/check-examples.py # tries the schema and the model on the examples
tools/check-projects.sh # links the pinned projects, compares with ../canopy and checks each graph
tools/compare-check.py  # compares the command with the schema and the model on altered graphs
tools/compare-lookup.sh # compares name lookup with the model on made-up programs
tools/build-wasm.sh OUT # builds the saved-view rules as WebAssembly
tools/test-compare.sh   # breaks copies of venation/ and checks that the comparisons notice
tools/test-diff.py      # breaks copies of the code behind `venation diff` and checks that its tests notice
```

The two `.py` scripts need uv. `tools/check-projects.sh` downloads InfiniTime, ripgrep and pip.

To compare the model with what canopy's Python decides on some code:

```bash
~/src/canopy/.venv/bin/python tools/record-canopy.py ~/some/code asked.json
lean/.lake/build/bin/replay asked.json
```

`tools/versions.sh` pins Aeneas, Charon and Rust, and `verify/lake-manifest.json` pins Mathlib.
