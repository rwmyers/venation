#!/usr/bin/env python3
"""Checks that the tests of `venation diff` notice mistakes. Each one below breaks a copy of the Rust
in one place, and the tests have to fail. They try fewer random edits here, to take a minute."""

import os
import shutil
import signal
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# name, file, the Rust as it is, the Rust with the mistake
MISTAKES = [
    ("files stay unmarked", "diff.rs", "if !before.contains(path) {", "if false {"),
    ("what's gone goes first", "diff.rs", "last = Some(here.to_string());", ""),
    ("a place that moves is no change", "diff.rs", 'what.push("at");', ""),
    ("members don't go along", "diff.rs", "if follow {", "if false {"),
    ("everything goes along", "diff.rs", "if follow {", "if true {"),
    ("the old place gets lost", "diff.rs", "if there != here {\n        old.insert", "if false {\n        old.insert"),
    ("a comment is a full change", "diff.rs", 'if only(&["doc"]) { "doc" }', 'if false { "doc" }'),
    ("targets are a full change", "diff.rs", 'if only(&["doc", "targets"])', "if false"),
    ("a chosen rename stays unsaid", "diff.rs", "if renames.chosen(id(is))", "if false"),
    ("certainty of links doesn't count", "diff.rs", "sure(was) == sure(link)", "true"),
    ("old references stay", "diff.rs", "let mut gone = renames.refer(link);", "let mut gone = link.clone(); gone.remove(\"to\");"),
    ("half a word counts as a name", "diff/renames.rs", "let part = |c: char| c.is_alphanumeric() ||", "let part = |c: char| c.is_alphanumeric() && c != 's' ||"),
    ("any old name is replaced in the new graph", "diff/renames.rs", "{ &self.words } else { &self.left }", "{ &self.words } else { &self.words }"),
    ("no name is replaced in the new graph", "diff/renames.rs", "if names.is_empty() {", "if names.is_empty() || side == Side::New {"),
    ("parameters keep the old name", "diff/renames.rs", "if fits && ", "if false && fits && "),
    ("callers of a renamed method change", "diff/renames.rs", "if side == Side::New || self.calls.is_empty()", "if true"),
    ("another kind can be a rename", "diff/renames.rs", 'if was["kind"] != is["kind"]', "if false"),
    ("a body without calls is enough", "diff/renames.rs", "calls.then(||", "(calls || true).then(||"),
    ("the arguments decide", "diff/steps.rs", "calls.push(callee(&plain).to_string());", "calls.push(plain.clone());"),
    ("all calls are alike", "diff/steps.rs", "if self.calls == other.calls { 20 } else { 0 }", "20"),
    ("all branches are alike", "diff/steps.rs", "else if inside >= 5 { inside * 2 } else { 0 }", "else { 1 + inside }"),
    ("a label has to stay", "diff/steps.rs", "else if inside >= 5 { inside } else { 0 }", "else { 0 }"),
    ("the end isn't lined up", "diff/steps.rs", "out.extend(old[old.len() - end..]", "out.extend(old[old.len() - end.saturating_sub(1)..]"),
    ("new before old", "diff/steps.rs", "} else if now == best[(i + 1) * wide + j] {", "} else if false {"),
    ("returns move", "diff/steps.rs", 'if step.step == "return" ||', "if"),
    ("a move forgets its targets", "diff/steps.rs", "there.get_mut(&step.whole)", "there.get_mut(&step.key)"),
    ("small steps move first", "diff/steps.rs", "std::cmp::Reverse(*size)", "*size"),
    ("a step moves to two places", "diff/steps.rs", "if !moved.contains(&(other as *const Tree)) {", "if true {"),
    ("other targets don't count", "diff/steps.rs", "if (&a.to, &a.certainty, &a.why) != (&b.to, &b.certainty, &b.why) {", "if false {"),
    ("an added case is silent", "diff/steps.rs", '_ => Some("added"),', "_ => None,"),
    ("the old line gets lost", "diff/steps.rs", 'was.insert("line".into(), pair.0.map(|old| old.line).into());', ""),
]


WORKERS = 6


def cargo(copy, *more):
    command = ["cargo", "test", "--offline", "--quiet", "--manifest-path", copy / "venation/Cargo.toml", "--config", "profile.test.opt-level=0", "--config", "profile.test.debug=false"]
    env = {**os.environ, "CARGO_BUILD_JOBS": "2", "RUST_BACKTRACE": "0", "EDITS": "30"}
    return subprocess.run([*command, *more], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60, env=env)


def attempt(copy, name, file, before, after):
    path = copy / "venation/src" / file
    rust = path.read_text()
    if rust.count(before) != 1:
        return f"WRONG  {name}: that Rust is there {rust.count(before)} times, so {file} must have changed"
    path.write_text(rust.replace(before, after))
    try:
        built = cargo(copy, "--no-run")
        if built.returncode:
            return f"WRONG  {name}: it doesn't build\n{built.stderr[-1500:]}"
        out = cargo(copy, "--lib", "diff").stdout + cargo(copy, "--test", "diff").stdout
    except subprocess.TimeoutExpired:
        return f"WRONG  {name}: the tests never end with it, so plant another one"
    finally:
        path.write_text(rust)
    failed = sorted({line.split()[1] for line in out.splitlines() if line.startswith("---- ")})
    return f"ok     {name}: {', '.join(failed)}" if failed else f"WRONG  {name}: not noticed"


def say(line):
    print(line, flush=True)
    return line


def work(copy, number):
    """Takes its share of the mistakes, all in one copy, so that what doesn't change is built once."""
    return [say(attempt(copy, *mistake)) for mistake in MISTAKES[number::WORKERS]]


signal.signal(signal.SIGTERM, lambda *_: sys.exit(1))  # so that the copies go away then too
with tempfile.TemporaryDirectory(prefix="venation-diff-") as folder:
    copies = [Path(folder) / str(number) for number in range(WORKERS)]
    for part in ("core", "schema", "venation"):
        shutil.copytree(ROOT / part, copies[0] / part, ignore=shutil.ignore_patterns("target"))
    good = cargo(copies[0])
    if good.returncode:
        sys.exit(f"The tests fail without a mistake.\n{good.stdout[-1500:]}{good.stderr[-1500:]}")
    for copy in copies[1:]:
        shutil.copytree(copies[0], copy)
    with ThreadPoolExecutor(WORKERS) as pool:
        said = [line for lines in pool.map(work, copies, range(WORKERS)) for line in lines]
sys.exit(any(line.startswith("WRONG") for line in said))
