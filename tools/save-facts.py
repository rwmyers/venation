"""Saves what canopy's Python scanners find in a folder, for `venation link`.

    ~/src/canopy/.venv/bin/python tools/save-facts.py FOLDER FACTS.json [GRAPH.json] [IGNORE...]

With GRAPH.json, it also writes the graph that Python makes from the same facts. The fields are
those of canopy/facts.py, and venation/src/facts.rs reads them. None and False are left out.
"""

import dataclasses
import json
import sys
from pathlib import Path

from canopy import facts, resolve
from canopy.scan import IGNORE, deep, graph_text, make_graph

def fields(entry, types, skip=()):
    found = {}
    for field in dataclasses.fields(entry):
        value = getattr(entry, field.name)
        # An empty list isn't always the same as none, as in a function's body or a type's bounds
        if field.name not in skip and value is not None and value is not False:
            found[field.name] = plain(value, types)
    return found


def plain(value, types):
    match value:
        case facts.TypeDecl():
            return {"class": types[value]}
        case facts.Expr() | facts.CallStep() | facts.If() | facts.Loop() | facts.Switch() | facts.Try() \
                | facts.Closure() | facts.Return() | facts.Bind() | facts.Block():
            inner = fields(value, types)
            name = type(value).__name__.removesuffix("Step")
            return {name: inner} if dataclasses.fields(value) else name
        case _ if dataclasses.is_dataclass(value):
            return fields(value, types)
        case frozenset():
            return sorted(value)
        case list() | tuple():
            return [plain(v, types) for v in value]
        case dict():
            return [[k, plain(v, types)] for k, v in value.items()]
    return value


def one_file(path, language, found):
    types = {decl: i for i, decl in enumerate(found.types)}
    return {
        "path": path, "language": language.name, "parse_errors": found.parse_errors,
        "types": [{**fields(d, types, ("owner",)), **({"owner": types[d.owner]} if d.owner else {}),
                   **({"constructor": name} if (name := language.constructor(d.name)) else {})}
                  for d in found.types],
        "fields": [{**fields(d, types, ("owner",)), "owner": types[d.owner]} for d in found.fields],
        "functions": [{**fields(d, types, ("owner",)), "params": plain(d.params, types), **owner(d.owner, types)}
                      for d in found.functions],
        "heritage": [{**fields(d, types, ("owner",)), **owner(d.owner, types)} for d in found.heritage],
        **{key: plain(getattr(found, key), types) for key in ("type_aliases", "name_aliases", "globs", "variables")},
    }


def owner(value, types):
    if value is None:
        return {}
    return {"owner": plain(value, types) if isinstance(value, facts.TypeDecl) else {"type": plain(value, types)}}


def every_language(languages, used):
    return [{"name": name, "virtual_why": languages[name].virtual_why,
             "override_is_virtual": languages[name].override_is_virtual, "library": languages[name].library}
            for name in sorted(used)]


@deep
def main(folder, out, graph_out=None, *ignore):
    folder, taken, build = Path(folder).resolve(), {}, resolve.build

    def watch(languages, files):
        taken["languages"] = every_language(languages, files)
        taken["files"] = [(path, languages[name], found) for name in files for path, found in files[name].items()]
        return build(languages, files)

    resolve.build = watch
    graph = make_graph(folder, folder.name, [*IGNORE, *ignore])
    resolve.build = build
    order = {entry["path"]: i for i, entry in enumerate(graph["files"])}
    found = {
        "project": graph["project"], **({"commit": graph["commit"]} if "commit" in graph else {}),
        "languages": taken["languages"],
        "files": [one_file(*f) for f in sorted(taken["files"], key=lambda f: order[f[0]])]}
    Path(out).write_text(json.dumps(found, ensure_ascii=False))
    if graph_out:
        Path(graph_out).write_text(graph_text(graph))


if __name__ == "__main__":
    main(*sys.argv[1:])
