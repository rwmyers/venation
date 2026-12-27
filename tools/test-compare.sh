#!/usr/bin/env bash
# Checks that tools/compare-check.py notices mistakes in the code that reads files. Each line
# below breaks a copy of venation/src/file.rs in one way, and the comparison has to fail.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# name @ the Rust as it is @ the Rust with the mistake
mistakes=(
  'line 0 allowed@whole(value, 1)@whole(value, 0)'
  'handlers skipped@required(step, "handlers", |v| self.branches(v, calls))@required(step, "handlers", |v| self.branches(v, &mut Vec::new()))'
  'cases skipped@required(step, "cases", |v| self.branches(v, calls))@required(step, "cases", |v| self.branches(v, &mut Vec::new()))'
  'else skipped@optional(step, "else", |v| self.steps(v, calls))@optional(step, "else", |v| self.steps(v, &mut Vec::new()))'
  'result type skipped@types.push(optional(item, "returns", type_of)?.flatten());@optional(item, "returns", type_of)?;'
  'field type skipped@types.push(optional(item, "type", type_of)?.flatten());@optional(item, "type", type_of)?;'
  'parameter types skipped@optional(item, "params", |v| list(v, param))?.unwrap_or_default();@{ optional(item, "params", |v| list(v, param))?; vec![] };'
  'same target twice allowed@Some(twice) => wrong(format!("{twice} is there twice")),@Some(_) => Ok(ids),'
  'end not checked@optional(place, "end", line)?;@'
  'path out of the folder allowed@|| path.split('"'/'"').any(|part| part == "..")@'
)

try() {
  local n=$1 name before after rust copy=$work/$1 file
  IFS=@ read -r name before after <<<"${mistakes[$n]}"
  mkdir "$copy"
  cp -r "$root"/{core,lean,schema,tools} "$copy"
  mkdir "$copy/venation"
  cp -r "$root"/venation/{Cargo.toml,Cargo.lock,src,examples} "$copy/venation"
  file=$copy/venation/src/file.rs
  rust=$(<"$file")
  printf '%s\n' "${rust/"$before"/"$after"}" >"$file"
  if cmp -s "$file" "$root/venation/src/file.rs"; then
    echo "WRONG  $name: the mistake wasn't made, so file.rs must have changed"
    return 1
  fi
  if "$copy/tools/compare-check.py" >"$copy/log" 2>&1 || ! grep -q "altered graphs" "$copy/log"; then
    echo "WRONG  $name: not noticed"
    tail -n 5 "$copy/log"
    return 1
  fi
  echo "ok     $name: $(grep "altered graphs" "$copy/log")"
}

failed=0
running=()
for n in "${!mistakes[@]}"; do try "$n" & running+=($!); done
for pid in "${running[@]}"; do wait "$pid" || failed=1; done
exit $failed
