"""Records what canopy's Python decides while it scans a folder, for lean/Replay.lean.

    ~/src/canopy/.venv/bin/python tools/record-canopy.py FOLDER OUT.json [IGNORE...]

It writes one entry per language: the classes, functions and names, then every question that
canopy asked about them, with its answer. Names are numbers, as in the model.
"""

import json
import sys
from pathlib import Path

from canopy import resolve
from canopy.scan import IGNORE, make_graph

asked = {}


def note(resolver, kind, key, answer):
    asked.setdefault(resolver, {}).setdefault(kind, {})[key] = answer


def ask(owner, name, record):
    """Wrap a method so that each outermost call is recorded."""
    original = getattr(owner, name)

    def wrapped(self, *args):
        result = original(self, *args)
        record(self, args, result)
        return result
    setattr(owner, name, wrapped)


def call(body, args, result):
    found, receivers, loose, exact = (*args, False)[:4]
    key = (tuple(found), tuple(receivers), loose, exact)
    note(body.resolver, "calls", key, (list(result[0]), result[1]["certainty"], result[1].get("why")))


def reach(resolver, args, result):
    value, path = args[:2]
    if len(args) == 2 and value.type:  # not a step inside another reach
        note(resolver, "reaches", (value.type, value.me, path),
             (list(result.classes), result.generic, result.loose))


def methods(resolver, args, result):
    note(resolver, "methods", args, list(result))


ask(resolve.Body, "judge", call)
ask(resolve.Resolver, "reach", reach)
ask(resolve.Resolver, "methods_named", methods)


def export(resolver):
    classes = {c: i for i, c in enumerate(sorted(resolver.classes, key=lambda c: c.id))}
    functions = {x: i for i, x in enumerate(sorted(resolver.functions, key=lambda x: x.id))}
    numbers, files = {}, {}

    def number(text):
        return numbers.setdefault(text, len(numbers))

    def full(name):
        return [number(part) for part in name.split("::")]

    def file(path):
        return files.setdefault(path, len(files))

    def kind(t):
        if t.is_self:
            return {"self": True}
        if t.bounds is not None:
            return {"generic": [kind(b) for b in t.bounds]}
        if t.through:
            return {"through": kind(t.through)}
        if t.ref is not None:
            return {"named": [full(c) for c in t.ref.candidates],
                    "ending": full(t.ref.text.removeprefix("::")) if t.ref.loose else None}
        return {}

    def index(table, entry):
        return None if entry is None else table[entry]

    why = {None: None, resolve.SEVERAL: "several", resolve.BY_NAME: "ending",
           resolver.language.virtual_why: "virtual"}
    questions = asked.get(resolver, {})
    return {
        "language": resolver.language.name,
        "overriding_makes_virtual": resolver.language.override_is_virtual,
        "classes": [{"bases": [classes[b] for b in c.bases], "file": file(c.file)} for c in classes],
        "functions": [{
            "owner": index(classes, x.owner), "name": number(x.main.name), "params": len(x.main.params),
            "suffix": number(x.main.suffix), "virtual": any(d.virtual for _, d in x.places),
            "static": x.main.static, "trait": bool(x.main.trait)} for x in functions],
        "names": {
            "classes": [[full(k), [classes[c] for c in v]] for k, v in resolver.types.items() if v],
            "type_aliases": [[full(k), kind(v)] for k, v in resolver.type_aliases.items()],
            "name_aliases": [[full(k), [full(c) for c in v.candidates]] for k, v in resolver.name_aliases.items()],
            "globs": [[full(k), [full(c) for ref in v for c in ref.candidates]] for k, v in resolver.globs.items()]},
        "calls": [{
            "functions": [functions[x] for x in found], "receivers": [classes[c] for c in receivers],
            "by_ending": loose, "exact": exact,
            "answer": [[functions[x] for x in targets], certainty, why[reason]]}
            for (found, receivers, loose, exact), (targets, certainty, reason) in questions.get("calls", {}).items()],
        "reaches": [{
            "type": kind(t), "me": index(classes, me), "file": file(path),
            "answer": [[classes[c] for c in found], generic, loose]}
            for (t, me, path), (found, generic, loose) in questions.get("reaches", {}).items()],
        "methods": [{
            "class": classes[start], "name": number(name), "answer": sorted(functions[x] for x in found)}
            for (start, name), found in questions.get("methods", {}).items()],
    }


folder, out, ignore = Path(sys.argv[1]).resolve(), Path(sys.argv[2]), sys.argv[3:]
make_graph(folder, folder.name, IGNORE + ignore)
out.write_text(json.dumps([export(r) for r in asked]))
