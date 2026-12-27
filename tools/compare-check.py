#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["jsonschema==4.26.0"]
# ///
"""Compares `venation check` with the schema and with the Lean model.

    tools/compare-check.py [COUNT] [SEED]

It alters the graphs in schema/examples at random. For each one, the command has to refuse the
file exactly when the schema does. If neither does, the command and the model's check have to
give the same answer: the same rule, at the same entry. It also compares the command and the
model on the graphs from tools/check-projects.sh, if they're there. Run ./prove first, because it
builds the model.
"""

import copy
import json
import os
import random
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from jsonschema import Draft202012Validator

ROOT = Path(__file__).resolve().parents[1]
COUNT = int(sys.argv[1]) if len(sys.argv) > 1 else 20_000
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
SCHEMA = Draft202012Validator(json.loads((ROOT / "schema/graph.schema.json").read_text()))
CARGO = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")) / "bin/cargo"
ODD = [None, True, 0, 1, 2.0, 1.5, -1, "", "x", [], {}, "cpp:", "Cpp:a", "cpp:gone", "/a", "../a", "a/../b", "a/..b"]


def places(value, found):
    """Every (container, key) in a graph."""
    for key in value if isinstance(value, dict) else range(len(value)):
        found.append((value, key))
        if isinstance(value[key], (dict, list)):
            places(value[key], found)
    return found


def alter(graph, pick):
    """Makes one change, mostly one that keeps the shape."""
    spots = places(graph, [])
    holder, key = pick.choice(spots)
    old = holder[key]
    match pick.randrange(12):
        case 0:
            del holder[key]
        case 1:
            holder[key] = copy.deepcopy(pick.choice(ODD))
        case 2 if isinstance(old, list) and old:
            old.insert(pick.randrange(len(old) + 1), copy.deepcopy(pick.choice(old)))
        case 3 if isinstance(old, dict):
            # Another object's field, or the same one under another name.
            other = pick.choice([o for o, _ in spots if isinstance(o, dict)])
            if other:
                name = pick.choice(list(other))
                old[name] = copy.deepcopy(other[name])
        case 4:
            certain = [h for h, k in spots if k == "certainty"]
            if certain:
                pick.choice(certain)["certainty"] = pick.choice(["certain", "guessed", "unknown"])
        case 5:
            why = [h for h, k in spots if k == "why"]
            if why:
                del pick.choice(why)["why"]
        case 6:
            bodies, items = graph.get("bodies"), graph.get("items")
            ids = [i["id"] for i in items if isinstance(i, dict) and "id" in i] if isinstance(items, list) else []
            if isinstance(bodies, dict) and bodies and ids:
                moved = bodies.pop(pick.choice(list(bodies)))
                bodies[str(pick.choice(ids))] = moved
        case 7:
            # A field, parameter or result whose type leads to some item.
            key = pick.choice(["type", "type", "returns"])
            holders = [h for h, k in spots if k in ("type", "kind") and isinstance(h, dict)]
            ids = [h[k] for h, k in spots if k in ("id", "owner") and isinstance(h, dict)]
            if holders and ids:
                pick.choice(holders)[key] = {"text": "T", "item": pick.choice(ids)}
        case _:
            # Another value from a field with the same name, or any id for an id.
            ids = isinstance(old, str) and ":" in old
            same = [h[k] for h, k in spots if (isinstance(h[k], str) and ":" in h[k] if ids else k == key)]
            holder[key] = copy.deepcopy(pick.choice(same))


def make(job):
    """Writes some altered graphs, and says which ones the schema accepts."""
    folder, seed, count = job
    pick = random.Random(seed)
    graphs = [json.loads(p.read_text()) for kind in ("good", "broken")
            for p in sorted((ROOT / "schema/examples" / kind).glob("*.json"))]
    graphs = [g for g in graphs if g["format"] == "venation"]
    # Half of them start from the largest one, which has every kind of step.
    largest = max(graphs, key=lambda g: len(json.dumps(g)))
    made = []
    for n in range(count):
        graph = copy.deepcopy(pick.choice([largest, pick.choice(graphs)]))
        for _ in range(pick.choice([1, 1, 2, 3])):
            alter(graph, pick)
        path = f"{folder}/{seed}-{n}.json"
        Path(path).write_text(json.dumps(graph))
        made.append((path, SCHEMA.is_valid(graph)))
    return made


def answers(command, paths):
    found = {}
    for start in range(0, len(paths), 1000):
        out = subprocess.run([command, *paths[start:start + 1000]], capture_output=True, text=True)
        if out.returncode not in (0, 1):
            sys.exit(f"{command} crashed: {out.stderr}")
        found.update(line.split(": ", 1) for line in out.stdout.splitlines())
    return found


def main():
    subprocess.run([CARGO, "build", "-q", "--release", "--example", "positions"], cwd=ROOT / "venation", check=True)
    rust = ROOT / "venation/target/release/examples/positions"
    lean = ROOT / "lean/.lake/build/bin/examples"
    wrong, seen = [], Counter()

    def compare(path, shaped):
        mine = rust_says.get(path, "nothing")
        if not shaped:
            seen["misshapen"] += 1
            if not mine.startswith("can't be read"):
                wrong.append((path, "the schema refuses it", mine))
        else:
            seen[mine.split(" at ")[0]] += 1
            if mine != lean_says.get(path, "nothing"):
                wrong.append((path, f"the model says {lean_says.get(path)}", mine))

    projects = sorted(str(p) for p in ROOT.glob(".tools/projects/graphs/*/graph.json"))
    with tempfile.TemporaryDirectory() as folder, ProcessPoolExecutor() as pool:
        jobs = 32
        made = [m for part in pool.map(make, [(folder, SEED * 1000 + n, COUNT // jobs) for n in range(jobs)]) for m in part]
        rust_says = answers(rust, [p for p, _ in made] + projects)
        lean_says = answers(lean, [p for p, shaped in made if shaped] + projects)
        for path, shaped in made:
            compare(path, shaped)
        for path, expected, mine in wrong[:10]:
            print(f"DIFFERENT  {expected}, and the command says {mine}\n  {Path(path).read_text()[:3000]}")
        print(f"{len(made)} altered graphs, {len(wrong)} different:")
        for answer, times in seen.most_common():
            print(f"  {times:6} {answer}")
        for path in projects:
            compare(path, True)
        print(f"{len(projects)} project graphs: " + ", ".join(sorted({rust_says[p] for p in projects})))
        for path, expected, mine in wrong[-len(projects):] if projects else []:
            if path in projects:
                print(f"DIFFERENT  {path}: {expected}, and the command says {mine}")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
