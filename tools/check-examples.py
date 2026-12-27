#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["jsonschema==4.26.0"]
# ///
"""Checks the schema and the model's check against schema/examples.

good/ has to pass both. broken/ has the right shape, and the model has to name the rule that the
file is called after. The schema has to refuse misshapen/. Build lean/ first.
"""

import json
import re
import subprocess
import sys
from pathlib import Path

from jsonschema import Draft202012Validator

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "schema/examples"


def schema(name):
    found = json.loads((ROOT / "schema" / name).read_text())
    Draft202012Validator.check_schema(found)
    return Draft202012Validator(found)


schemas = {"canopy-graph": schema("canopy-graph.schema.json")}
newest = schema("graph.schema.json")
wrong = []
files = {kind: sorted((EXAMPLES / kind).glob("*.json")) for kind in ("good", "broken", "misshapen")}

for kind, paths in files.items():
    for path in paths:
        graph = json.loads(path.read_text())
        error = next(schemas.get(graph["format"], newest).iter_errors(graph), None)
        if (error is None) != (kind != "misshapen"):
            wrong.append(f"{kind}/{path.name}: the schema says {error.message[:200] if error else 'ok'}")

judged = files["good"] + files["broken"]
out = subprocess.run([ROOT / "lean/.lake/build/bin/examples", *judged], capture_output=True, text=True).stdout
answers = dict(line.split(": ", 1) for line in out.splitlines())
for path in judged:
    answer = answers.get(str(path), "nothing").split(" at ")[0]
    expected = "ok" if path.parent.name == "good" else path.stem
    if answer != expected:
        wrong.append(f"{path.parent.name}/{path.name}: the model says {answer}, not {expected}")

# Every rule in FORMAT.md needs an example that breaks it.
rules = set(re.findall(r"^\| `(\w+)` \|", (ROOT / "FORMAT.md").read_text().split("## Rules")[1], re.M))
if rules != {path.stem for path in files["broken"]}:
    wrong.append(f"no example, or no rule, for {rules ^ {path.stem for path in files['broken']}}")

print("\n".join(wrong) or ", ".join(f"{len(paths)} {kind}" for kind, paths in files.items()) + ": all as expected")
sys.exit(bool(wrong))
