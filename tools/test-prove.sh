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
  "same id twice|ids[i - 1] >= ids[i]|ids[i - 1] > ids[i]"
  "target not checked|has_id(ids, link.source) && has_id(ids, link.target)|has_id(ids, link.source)"
  "search skips an id|low = middle + 1|low = middle + 2"
  "search never ends|high = middle;|high = middle + 1;"
  "search can overflow|low + (high - low) / 2|(low + high) / 2"
  "wrong link named|return Some(i)|return Some(0)"
  "keeps the gone places|if has_id(ids, item)|if !has_id(ids, item)"
  "place gets another row|let row = places[i].row|let row = places[0].row"
)

try() {
  local n=$1 name before after want=3 got=0 rust copy=$work/$1
  IFS='|' read -r name before after <<<"${mistakes[$n]}"
  mkdir "$copy"
  cp -r "$root"/{core,lean,verify,tools,prove} "$copy"
  ln -s "$root/.tools" "$copy/.tools"
  if [ -z "$before" ]; then
    want=0
  else
    rust=$(<"$copy/core/src/lib.rs")
    printf '%s\n' "${rust/"$before"/"$after"}" >"$copy/core/src/lib.rs"
    if cmp -s "$root/core/src/lib.rs" "$copy/core/src/lib.rs"; then
      echo "WRONG  $name: the mistake wasn't made, so core/ must have changed"
      return 1
    fi
  fi
  [ -z "${SHOW:-}" ] || diff "$root/core/src/lib.rs" "$copy/core/src/lib.rs" || true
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
