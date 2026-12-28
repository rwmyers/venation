#!/usr/bin/env bash
# Checks that the comparisons notice mistakes in the Rust that isn't proven. Each line below breaks
# a copy of it in one way, and the comparison has to find a difference.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# name @ the Rust as it is @ the Rust with the mistake
# In venation/src/file.rs, for tools/compare-check.py
reading=(
  'line 0 allowed@whole(value, 1)@whole(value, 0)'
  'handlers skipped@required(step, "handlers", |v| branches(v, calls))@required(step, "handlers", |v| branches(v, &mut Vec::new()))'
  'cases skipped@required(step, "cases", |v| branches(v, calls))@required(step, "cases", |v| branches(v, &mut Vec::new()))'
  'else skipped@optional(step, "else", |v| steps(v, calls))@optional(step, "else", |v| steps(v, &mut Vec::new()))'
  'result type skipped@types.push(optional(item, "returns", type_of)?.flatten());@optional(item, "returns", type_of)?;'
  'field type skipped@types.push(optional(item, "type", type_of)?.flatten());@optional(item, "type", type_of)?;'
  'parameter types skipped@optional(item, "params", |v| list(v, param))?.unwrap_or_default();@{ optional(item, "params", |v| list(v, param))?; vec![] };'
  'same target twice allowed@Some(twice) => wrong(format!("{twice} is there twice")),@Some(_) => Ok(ids),'
  'an empty comment allowed@"namespace", "form", "doc"]@"namespace", "form"]'
  'end not checked@optional(place, "end", line)?;@'
  'path out of the folder allowed@|| path.split('"'/'"').any(|part| part == "..")@'
)
# In venation/src/lookup.rs, for tools/compare-lookup.sh
lookup=(
  'shortest start first@let mut end = full.len();@let mut end = full.find("::").unwrap_or(full.len());'
  'glob for the whole name@if !rest.is_empty() {@if true {'
  'gives up after a few names@const MOST_NAMES: usize = 61;@const MOST_NAMES: usize = 4;'
  'the last alias counts@return alias.candidates.iter().find_map(@return alias.candidates.iter().rev().find_map('
  'an ending inside a part@let ending = format!("::{text}");@let ending = text.to_string();'
  'endings of aliases skipped@.chain(self.type_aliases.ending_in(text))@'
  'ending counts as the full name@Some(meaning) => (meaning, false),
                None if name.loose => (self.ending_in(&name.text), true),@Some(meaning) => (meaning, false),
                None if name.loose => (self.ending_in(&name.text), false),'
  'other files count too@if here.is_empty() { classes } else { here }@{ let _ = here; classes }'
  'bounds forget the ending@reach.by_ending |= one.by_ending;@'
  'an alias stops the search@if !followed.insert(name) {@if !followed.insert(name) || followed.len() > 1 {'
  'trait methods first@return if own.is_empty() { found } else { own };@return found;'
  'bases before the class@if !found.is_empty() {@if !found.is_empty() && level.len() > 1 {'
)

try() {
  local n=$1 name before after rust copy=$work/$1 where=file.rs file
  local compare=(tools/compare-check.py) mistake=${mistakes[$1]}
  if [ "$n" -ge ${#reading[@]} ]; then
    where=lookup.rs
    compare=(tools/compare-lookup.sh 3000)
  fi
  IFS=@ read -r -d '' name before after < <(printf '%s\0' "$mistake") || true
  mkdir "$copy"
  cp -r "$root"/{core,lean,schema,tools} "$copy"
  mkdir "$copy/venation"
  cp -r "$root"/venation/{Cargo.toml,Cargo.lock,src,examples} "$copy/venation"
  file=$copy/venation/src/$where
  rust=$(<"$file")
  printf '%s\n' "${rust/"$before"/"$after"}" >"$file"
  if cmp -s "$file" "$root/venation/src/$where"; then
    echo "WRONG  $name: the mistake wasn't made, so $where must have changed"
    return 1
  fi
  if timeout 300 "$copy/${compare[@]}" >"$copy/log" 2>&1 || ! grep -qE "[1-9][0-9]* different" "$copy/log"; then
    echo "WRONG  $name: not noticed"
    tail -n 5 "$copy/log"
    return 1
  fi
  echo "ok     $name: $(grep -oE "[1-9][0-9]* different" "$copy/log" | head -n 1)"
  rm -rf "$copy"
}

mistakes=("${reading[@]}" "${lookup[@]}")
failed=0
running=()
for n in "${!mistakes[@]}"; do
  try "$n" & running+=($!)
  if [ ${#running[@]} -eq 8 ]; then
    wait "${running[0]}" || failed=1
    running=("${running[@]:1}")
  fi
done
for pid in "${running[@]}"; do wait "$pid" || failed=1; done
exit $failed
