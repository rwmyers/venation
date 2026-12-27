#!/usr/bin/env bash
# Checks that ./prove notices mistakes. Each line below breaks a copy of core/ in one way, and
# the copy has to be translated and then fail its proofs. An unchanged copy has to pass.
# SHOW=1 prints each mistake.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# file | name | the Rust as it is | the Rust with the mistake
mistakes=(
  "|unchanged||"
  "graph.rs|same id twice|items[i - 1].id >= items[i].id|items[i - 1].id > items[i].id"
  "graph.rs|search skips an id|low = middle + 1|low = middle + 2"
  "graph.rs|search never ends|high = middle;|high = middle + 1;"
  "graph.rs|search can overflow|low + (high - low) / 2|(low + high) / 2"
  "graph.rs|trait methods can't be called|Kind::Method => true|Kind::Method => false"
  "graph.rs|field of any class|Some(o) => o == owner|Some(_) => true"
  "graph.rs|owner can be itself|} else if owner == item.id {|} else if false {"
  "graph.rs|types not checked|if !all_classes(&g.items, &item.types)|if false"
  "graph.rs|only the first file checked|return false;
        }
        i += 1;
    }
    true
}

fn certainty_problem|return false;
        }
        return true;
    }
    true
}

fn certainty_problem"
  "graph.rs|functions can inherit|LinkKind::Inherits => is_class(|LinkKind::Inherits => is_class_or_function("
  "graph.rs|target not checked|Some(target) => is_class(items, target)|Some(_) => true"
  "graph.rs|certain can have none|if targets == 1 {|if targets <= 1 {"
  "graph.rs|guess needs no reason|} else if reason {|} else if true {"
  "graph.rs|wrong link named|spot: Spot::Link(i)|spot: Spot::Link(0)"
  "graph.rs|wrong body named|Spot::Call(body, i)|Spot::Call(i, i)"
  "graph.rs|wrong rule named|Some(Rule::ViaOfAnotherClass)|Some(Rule::ViaNotAField)"
  "graph.rs|bodies not checked|first_body_problem(&g.items, &g.bodies)|None"
  "calls.rs|only direct subclasses|let mut more = true;
    while more {
        more = mark_more(classes, top, &mut marked);
    }|mark_more(classes, top, &mut marked);"
  "calls.rs|marks a class twice, forever|if !marked[i] {|if true {"
  "calls.rs|a class is below itself|if owner == top {|if false {"
  "calls.rs|bases aren't checked|if marked[base] {|if false {"
  "calls.rs|const doesn't count|f.params == base.params && f.suffix == base.suffix|f.params == base.params"
  "calls.rs|static methods can be virtual|if f.is_static {|if false {"
  "calls.rs|overriding isn't enough|} else if p.overriding_makes_virtual {|} else if false {"
  "calls.rs|only the first receiver counts|if is_below(classes, function, tops[i]) {
            return true;
        }
        i += 1;|return is_below(classes, function, tops[i]);"
  "calls.rs|lists the method itself again|if contains(&found.functions, position) {|if false {"
  "calls.rs|lists any method below|if overrides_any(p, f, direct) {|if true {"
  "calls.rs|leaves the others out|join(direct, &instead)|direct"
  "calls.rs|virtual call is certain|if any_virtual(p, &direct) {|if false {"
  "calls.rs|exact call is a guess|if !found.exact {|if true {"
  "calls.rs|two targets are certain|if direct.len() > 1 {|if direct.len() > 2 {"
  "calls.rs|ending is certain|} else if found.by_ending {|} else if false {"
  "calls.rs|generic link is certain|} else if generic {|} else if false {"
  "views.rs|ids out of range allowed|if ids[i] >= count {|if false {"
  "views.rs|one past the end allowed|if ids[i] >= count {|if ids[i] > count {"
  "views.rs|old items are new|new: without(matching, &known)|new: without(matching, &existing)"
  "views.rs|gone means not matching|let existing = mark(count, exist);|let existing = mark(count, matching);"
  "views.rs|saving keeps every place|if is_marked(marked, places[i].item) {|if true {"
  "views.rs|existing ids can move|if any_marked(old, &mark(count, exist)) {|if false {"
  "views.rs|two can become one|if once(count, new).len() != new.len() {|if false {"
  "views.rs|one can become two|if once(count, old).len() != old.len() {|if false {"
  "views.rs|a chain of moves allowed|!any_marked(new, &mark(count, old))|true"
  "views.rs|the new place wins|if !is_marked(taken, place.item) {|if true {"
  "views.rs|both places go|if is_marked(placed, moves[i].old) {|if true {"
  "views.rs|repeats stay|if !is_marked(&seen, id) {|if true {"
  "views.rs|half is enough|(larger(pair.before, pair.after) as u64) < 2|(larger(pair.before, pair.after) as u64) <= 2"
  "views.rs|counts can overflow|let of_a = (a.shared as u64) * (larger(b.before, b.after) as u64);|let of_a = (a.shared * larger(b.before, b.after)) as u64;"
  "views.rs|smaller share first|of_b < of_a|of_a < of_b"
  "views.rs|title doesn't matter|} else if a.same_title != b.same_title {|} else if false {"
  "views.rs|half isn't sorted|&sorted(pairs, start + left, right)|&sorted(pairs, start, right)"
  "views.rs|merge drops the rest|append(append(out, a, i), b, j)|append(out, a, i)"
  "views.rs|new class offered twice|if chosen[i].new == pair.new {|if false {"
)

try() {
  local n=$1 name before after where want=3 got=0 rust copy=$work/$1
  IFS='|' read -r -d '' where name before after < <(printf '%s\0' "${mistakes[$n]}") || true
  mkdir "$copy"
  cp -r "$root"/{lean,tools,prove} "$copy"
  tar -C "$root" --exclude=verify/.lake/packages -c verify | tar -C "$copy" -x
  mkdir "$copy/core"
  cp -r "$root"/core/{Cargo.toml,Cargo.lock,src} "$copy/core"
  ln -s "$root/.tools" "$copy/.tools"
  if [ -z "$before" ]; then
    want=0
  else
    rust=$(<"$copy/core/src/$where")
    printf '%s\n' "${rust/"$before"/"$after"}" >"$copy/core/src/$where"
    if cmp -s "$root/core/src/$where" "$copy/core/src/$where"; then
      echo "WRONG  $name: the mistake wasn't made, so $where must have changed"
      return 1
    fi
  fi
  [ -z "${SHOW:-}" ] || [ -z "$before" ] || diff "$root/core/src/$where" "$copy/core/src/$where" || true
  "$copy/prove" >"$copy/log" 2>&1 || got=$?
  if [ $got -ne $want ]; then
    echo "WRONG  $name: ./prove gave $got, not $want"
    tail -n 30 "$copy/log"
    return 1
  fi
  echo "ok     $name: $(tail -n 1 "$copy/log")"
  rm -rf "$copy"
}

failed=0
running=()
for n in "${!mistakes[@]}"; do
  try "$n" & running+=($!)
  # Four at a time, because each one loads Mathlib.
  if [ ${#running[@]} -eq 4 ]; then
    wait "${running[0]}" || failed=1
    running=("${running[@]:1}")
  fi
done
for pid in "${running[@]}"; do wait "$pid" || failed=1; done
exit $failed
