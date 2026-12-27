# Venation spec: canopy’s graph as its own project

Dec 27, 2026 · @Russell Myers

Canopy’s graph moves into its own Rust project, which canopy depends on. Lean proves the rules that decide three things: whether a graph is valid, which calls are marked certain, and where your saved boxes go after a rescan. The rest of canopy then moves to Rust too, with tests instead of proofs. The Python version keeps working until the Rust one gives the same output.

*This copy has changes that Russell agreed to on Dec 27, 2026, after milestone 2: what “new” means, renames without an old place, two more rules for the check, `const` in C++, and renaming `owner`. The Claude Doc doesn’t have them.*

Venation is a working name.

## For you to decide

1. **Name:** I suggest venation, the pattern of veins in a leaf. It was free on crates.io and PyPI today. Changing it later means renaming the repo and one word in the file format.
2. **How much to prove first:** I suggest the three rules above. Following names through aliases and types would be compared with a Lean model on random inputs instead. Proving that too is possible later, and it would likely be the largest proof here.
3. **A stop to read the Lean model:** I suggest one after milestone 2, before the Rust is written, as you did in reminder. The proofs only show that the Rust follows the model, so the model is the part worth your time.

## How the parts fit

*Diagram: Canopy reads code and draws, venation decides (how the parts fit · blue is the new project)*

Scanners, in canopy · tree-sitter, with one file · per language\
venation, the new Rust project\
facts: types, fields and calls\
Link · what each call reaches, · and how certain that is\
Check · every id exists, and the · format's rules hold\
Carry over · saved places, renames, · new and gone marks\
graph.json · rebuilt by every scan\
Web UI, in canopy · filters and draws, still · in TypeScript\
as WebAssembly

Venation knows nothing about tree-sitter, any one language, drawing or the chat box. Another tool, such as a clang-based scanner, could later send it the same facts or write a graph file directly.

| Part | Project | How it’s checked |
| --- | --- | --- |
| Whether a graph is valid | venation | Proven |
| Which targets a call gets, and whether it’s certain | venation | Proven |
| Saved places, new and gone marks, renames | venation | Proven |
| Following names, aliases and types to a class | venation | Compared with a Lean model |
| JSON, and turning names into numbers | venation | Tested |
| C++, Rust and Python scanners | canopy | Tested against the answer files |
| Files, Git, local server, chat tools | canopy | Tested |
| Filters, layout and drawing | canopy, in TypeScript | Tested, as now |

- **Proven** parts are small and work on numbers and lists, which [Aeneas](https://github.com/AeneasVerif/aeneas) handles. It turns the Rust into Lean, and Lean checks it against the model.
- **Compared** means a Lean model and the Rust get the same random inputs and must agree. [Cedar](https://arxiv.org/abs/2407.01688), Amazon’s permission language, is checked this way.
- **Tested** parts handle text, files or tree-sitter. Tree-sitter is written in C, which Aeneas can’t read.

## What the proofs will say

1. **Nothing dangles.** If the check passes, no id is used twice, and every item that a link, owner, field or call names exists and is the right kind. Names from outside the project stay plain text.
2. **Certain means one.** A call or link marked certain has exactly one target, matched by its full name. A virtual or trait method is only certain when the code names that exact method.
3. **Guesses are complete, by canopy’s rule.** A guessed virtual call lists the method itself and every one in a subclass with the same name and number of parameters, and nothing else. In C++, `const` has to match too.
4. **Saved places survive.** A box whose item still exists keeps its position and size. Accepting a rename gives the new item the old one’s place and moves nothing else. If the old one had no place, the new one keeps its own.
5. **Marks are right.** An item is new only if it matches your filters now and didn’t when you saved. It may have been in the code already. It’s gone only if it was there and no longer exists.
6. **No crash and no endless loop** in any proven function, for any input.

**What they won’t say**

- **That the rules fit the language.** The wrongly certain `super()` call in Python is a scanner telling the linker that the code names one exact method. The linker then does what it should with a wrong fact, so tests still have to catch this kind.
- **That the parts around the core are right.** A wrong line number, a misread file or a mix-up when names become numbers is outside the proofs.
- **That the tools are right.** You still trust Lean, Aeneas, its Rust reader Charon, and the Rust compiler.

## What I tried

I took six small functions through the whole chain in my cloud computer, not on nexus. They check that ids are in order and that both ends of every link exist, and they keep the saved places of items that still exist.

- **It works.** All proofs pass with no gaps, and they rely only on Lean’s three standard axioms.
- **It catches mistakes.** I broke the Rust in three ways, and the proofs failed each time. One mistake, allowing the same id twice, got past my unit test.
- **It costs about three lines of proof per line of Rust:** 248 for 81. The real rules are harder, so expect more.
- **Rust reads code the same way as Python.** I parsed 618 files from InfiniTime and ripgrep with both. With the published C++ grammar, 17 files came out differently. With the exact version that canopy uses today, all 618 match.

Writing the rules down also turned up a flaw in today’s web UI. Say you accept a rename for a class that has another class inside it, and the new inner class already has a place. One of the two places is lost, and which one depends on their order in the file. The new rule is that the old place wins, as it already does for the outer class.

## Graph format

**What stays:** items, links, bodies, the three certainty words, relative paths, and above all the ids. Your saved views refer to those ids, so old views keep opening.

| Today | New |
| --- | --- |
| Called `canopy-graph`, version 1 | Called `venation`, version 1 |
| The schema checks only the shape | `venation check graph.json` also checks the rules below |
| The reason for a guess is free text | One of a few fixed codes, and the web UI supplies the words |

**Rules the check enforces**

- No two items share an id, and every id that’s mentioned exists.
- An owner is a class, `via` is a field, and calls go to functions or methods.
- Nothing is its own owner, and `via` is a field of the class the link starts at. A class with a field of its own type is fine.
- `certain` has exactly one target, `guessed` has at least one and a reason, and `unknown` has none.
- Every place an item appears is in a listed file.

**Versions**

- The number goes up only when an older reader would misread the file. A new optional field doesn’t raise it.
- Readers skip fields they don’t know, and refuse a newer version number.
- There’s no converter, because a scan rebuilds the graph. During the move, the web UI reads both names.

## Replacing the Python version

- **Same output first.** The Rust version writes today’s format until its files match Python’s byte for byte. The new name and codes come after that.
- **What’s compared:** the three samples at both tags, InfiniTime at 840348c, ripgrep at 496a9db, and one public Python project.
- **Pinned grammars.** Rust uses the exact grammar versions inside today’s Python package, including tree-sitter-cpp at 12bd6f7.
- **No fixes mixed in.** A bug found on the way is fixed in Python first, with a line in an answer file, so both versions are held to it.
- **Python goes last.** Its code is removed only after you’ve used the Rust version and say so. A Git tag keeps it.

## Milestones

Each one ends in something you can run, and the next starts only when its check passes.

1. **Project and tools:** the trial moves to `~/src/venation`, with one command that translates the Rust and runs the proofs. **Check:** it passes, and fails on a copy with a deliberate mistake.
2. **Format and Lean model:** the written format, its schema, good and broken example graphs, and the model with its theorems. **Check:** the model builds with no gaps and without Mathlib. Then it stops for you to read it.
3. **Checker:** `venation check`, proven. **Check:** it accepts every graph canopy makes today from the projects above, and gives the right reason for each broken example.
4. **Linking:** Python saves the facts its scanners find, and Rust links them. **Check:** items, links and bodies equal Python’s on all those projects, statements 2 and 3 are proven, and the name lookup agrees with its Lean model on random inputs.
5. **Saved views:** the web UI uses the Rust rules. **Check:** statements 4 and 5 are proven, and today’s browser tests for saved views pass, plus a new one for the inner class case.
6. **C++ and Rust scanners in Rust.** **Check:** `graph.json` equals Python’s byte for byte.
7. **Python scanner, server, chat tools and commands in Rust.** **Check:** the same for Python code, and all of canopy’s existing tests pass against the Rust version.
8. **Switch over:** the new format name and reason codes, and the item field `owner` becomes `declared_in`. **Check:** your existing saved views open unchanged, and the Python code goes once you say so.

## Details for the build

**The new repo**

```text
~/src/venation/
  FORMAT.md    the written format
  schema/      JSON Schema, plus good and broken example graphs
  lean/        the model and theorems, no Mathlib
  core/        the proven Rust, no dependencies
  verify/      what Aeneas makes from core/, and the proofs
  venation/    JSON, names, name lookup, the check command
  VERIFY.md    one row per function: proven, compared or tested
```

**Keeping the core provable**

- Names become numbers in a sorted table before they reach the core, so it never handles text. Nested call steps become flat rows.
- Plain `while` loops over `Vec`s, safe Rust only. An inner loop that has to return early goes in its own function, because Aeneas doesn’t support that yet.
- The core checks its own input. In the trial, the final theorem needs no “assuming the ids are sorted”.

**How canopy uses it**

- Canopy names a tagged version of the local repo, so a change in venation can’t break it by surprise.
- The web page runs the saved-view rules as WebAssembly, compiled from the same Rust and served from nexus. It still loads nothing from the internet.
- The page’s TypeScript types are made from the schema.
- Building canopy needs only Rust and Node. Lean and Aeneas are needed only to run the proofs again.

**Tool versions:** start from the Aeneas commit that reminder pins, b434e6e, so both projects can share one setup.

**Left for later:** the `super()` fix, macros and overloads, and state diagrams.

## Not checked

- Anything on nexus. I read canopy’s code through its build session’s record, not from the repo.
- The Aeneas commit that reminder pins. The trial used 5a1b6eb, from Dec 25.
- The proofs for linking and renames, which are harder than the ones I tried.
- The WebAssembly version in a browser. The trial core compiles to it, but I didn’t run it there.
- The Python grammar, which I didn’t compare between the two versions.

The trial’s code is in the project files, under canopy/venation-trial.
