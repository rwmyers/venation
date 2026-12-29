# venation

A graph of a codebase: its classes, functions and fields, and what calls or uses what. A scanner reports the facts it finds in the source. Venation links them, checks the result and writes one JSON file, `graph.json`. It can also compare two graphs.

It knows nothing about any one language, and it doesn't parse or draw. [Canopy](https://github.com/rwmyers/canopy) does that: it scans C++, Rust and Python, and draws class and sequence diagrams from the graph.

What sets it apart is that its main rules are proven. A model in [Lean](https://lean-lang.org) says what they are, and Lean has checked that the Rust in `core/` follows it.

It's a prototype. The format can still change.

## What's proven, and what's only tested

| | |
| --- | --- |
| **Proven** | Whether a graph is valid. Which targets a call or link gets, and whether that's certain or a guess. Saved views: which places survive a change, what counts as new or gone, and which classes were likely renamed. None of these crash or run forever |
| **Compared with the model on random input** | How a name leads to a class or method |
| **Tested** | Reading and writing files, joining the facts, comparing two graphs, and the command |

The proofs show that the Rust follows the model, not that the model is what you want. You also have to trust Lean, and the tools that translate the Rust for it, Charon and Aeneas. [VERIFY.md](VERIFY.md) goes through every part.

## Build it

It needs only Rust:

```bash
git clone https://github.com/rwmyers/venation
cd venation/venation
cargo test
cargo build --release     # makes target/release/venation
```

The commands below run from the top folder of the repo.

## Check a graph

```bash
cargo run --release --manifest-path venation/Cargo.toml -- check graph.json
```

It prints `ok`, or the first rule that's broken and where. `FORMAT.md` lists the rules. To try it on a graph from this repo, use `schema/examples/good/heater.json`. It exits with 0 if all files are ok, 1 if one breaks a rule, and 2 if one can't be read.

## Make a graph from facts

```bash
../canopy/.venv/bin/python tools/save-facts.py ~/some/code facts.json
cargo run --release --manifest-path venation/Cargo.toml -- link facts.json > graph.json
```

The first line runs canopy's Python scanners, with canopy set up next to this folder, and saves what they found. The second links it, and gives the same graph as canopy's Python.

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

## Check the proofs

You need Linux on x86-64, rustup, curl, git and 13 GB. Everything goes into `.tools/` in this folder. Delete that folder to remove it.

```bash
tools/setup.sh          # once
./prove                 # translates core/ and checks every proof
tools/test-prove.sh     # breaks copies of core/ and checks that ./prove notices
```

These check the rest. The first four need the proof tools too:

```bash
tools/check-examples.py # tries the schema and the model on the examples
tools/compare-check.py  # compares the command with the schema and the model on altered graphs
tools/compare-lookup.sh # compares name lookup with the model on made-up programs
tools/test-compare.sh   # breaks copies of venation/ and checks that the comparisons notice
tools/test-diff.py      # breaks copies of the code behind `venation diff` and checks that its tests notice
tools/check-projects.sh # links nine project versions, and compares with canopy's Python
```

`check-examples.py` and `compare-check.py` need [uv](https://docs.astral.sh/uv/). `check-projects.sh` needs canopy next to this folder, downloads InfiniTime, ripgrep and pip, and also uses three sample projects that aren't published, so it can't run in full from a fresh clone.

To compare the model with what canopy's Python decides on some code:

```bash
../canopy/.venv/bin/python tools/record-canopy.py ~/some/code asked.json
lean/.lake/build/bin/replay asked.json
```

`tools/build-wasm.sh OUT` builds the saved-view rules as WebAssembly, for canopy's web page. `tools/versions.sh` pins Aeneas, Charon and Rust, and `verify/lake-manifest.json` pins Mathlib.

## Known limits

- The graph is only as good as the facts. Venation sees no source code, and marks what it can't settle as guessed or unknown.
- Two classes that each claim to be declared inside the other pass the check.
- Comparing two graphs is tested, not proven, apart from the rule that suggests renamed classes.
- Items can have a documentation comment, but only canopy's Rust version fills it in.

[docs/spec.md](docs/spec.md) is the original plan with later decisions, and [docs/status.md](docs/status.md) says what was done and checked along the way.

## License

[MIT](LICENSE)
