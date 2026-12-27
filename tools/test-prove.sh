#!/usr/bin/env bash
# Checks that ./prove notices mistakes. Each line below breaks a copy of core/ in one way, and
# the copy has to be translated and then fail its proofs. An unchanged copy has to pass.
# SHOW=1 prints each mistake.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# name | the Rust as it is | the Rust with the mistake
mistakes=(
  "unchanged||"
  "same id twice|items[i - 1].id >= items[i].id|items[i - 1].id > items[i].id"
  "search skips an id|low = middle + 1|low = middle + 2"
  "search never ends|high = middle;|high = middle + 1;"
  "search can overflow|low + (high - low) / 2|(low + high) / 2"
  "trait methods can't be called|Kind::Method => true|Kind::Method => false"
  "field of any class|Some(o) => o == owner|Some(_) => true"
  "owner can be itself|} else if owner == item.id {|} else if false {"
  "types not checked|if !all_classes(&g.items, &item.types)|if false"
  "only the first file checked|return false;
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
  "functions can inherit|LinkKind::Inherits => is_class(|LinkKind::Inherits => is_class_or_function("
  "target not checked|Some(target) => is_class(items, target)|Some(_) => true"
  "certain can have none|if targets == 1 {|if targets <= 1 {"
  "guess needs no reason|} else if reason {|} else if true {"
  "wrong link named|spot: Spot::Link(i)|spot: Spot::Link(0)"
  "wrong body named|Spot::Call(body, i)|Spot::Call(i, i)"
  "wrong rule named|Some(Rule::ViaOfAnotherClass)|Some(Rule::ViaNotAField)"
  "bodies not checked|first_body_problem(&g.items, &g.bodies)|None"
)

try() {
  local n=$1 name before after want=3 got=0 rust copy=$work/$1
  IFS='|' read -r -d '' name before after < <(printf '%s\0' "${mistakes[$n]}") || true
  mkdir "$copy"
  cp -r "$root"/{core,lean,verify,tools,prove} "$copy"
  ln -s "$root/.tools" "$copy/.tools"
  if [ -z "$before" ]; then
    want=0
  else
    rust=$(<"$copy/core/src/graph.rs")
    printf '%s\n' "${rust/"$before"/"$after"}" >"$copy/core/src/graph.rs"
    if cmp -s "$root/core/src/graph.rs" "$copy/core/src/graph.rs"; then
      echo "WRONG  $name: the mistake wasn't made, so core/ must have changed"
      return 1
    fi
  fi
  [ -z "${SHOW:-}" ] || diff "$root/core/src/graph.rs" "$copy/core/src/graph.rs" || true
  "$copy/prove" >"$copy/log" 2>&1 || got=$?
  if [ $got -ne $want ]; then
    echo "WRONG  $name: ./prove gave $got, not $want"
    tail -n 30 "$copy/log"
    return 1
  fi
  echo "ok     $name: $(tail -n 1 "$copy/log")"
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
