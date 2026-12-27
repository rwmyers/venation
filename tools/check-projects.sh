#!/usr/bin/env bash
# Scans the pinned projects with canopy's Python and runs `venation check` on each graph.
# The code goes into .tools/projects/code, and the graphs into .tools/projects/graphs.
# CANOPY is the folder with canopy in it.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
canopy=${CANOPY:-$root/../canopy}
place=$root/.tools/projects
export PATH=${CARGO_HOME:-$HOME/.cargo}/bin:$PATH
mkdir -p "$place/code" "$place/graphs"

# name | where from | commit | what to skip
projects=(
  "firmware-v1|$canopy-sample-firmware|5f83490bb90a31395c398c74226bbae4d0a2af95|"
  "firmware-v2|$canopy-sample-firmware|3f2492d4ece2c78f774f2cc553dfc1a07434632c|"
  "notes-v1|$canopy-sample-notes|635776a6b5cff94fbd0d500a2341e9ae49ab39f3|"
  "notes-v2|$canopy-sample-notes|d447e9be665f65586446ad8f242b4cf733e4e1f4|"
  "sensor-v1|$canopy-sample-sensor|b09a347741cbdd386e1e6ef48ca0967ba5462e7e|"
  "sensor-v2|$canopy-sample-sensor|c5f114ce479c958d64414144b9b6988c5439e38b|"
  "InfiniTime|https://github.com/InfiniTimeOrg/InfiniTime|840348c7541c78adbc996c905528debaf5d46669|src/libs src/FreeRTOS"
  "ripgrep|https://github.com/BurntSushi/ripgrep|496a9db8afade4e21334133af92fabff15f7cf4e|tests benches"
  "pip|https://github.com/pypa/pip|4a0f8bbcfc8057154d16a88632ea43389116d992|"
)

scan() {
  local name from commit skip folder ignore=()
  IFS='|' read -r name from commit skip <<<"$1"
  folder=$place/code/$name
  if [ ! -d "$folder/.git" ]; then
    rm -rf "$folder"
    git init -q "$folder"
    git -C "$folder" remote add origin "$from"
  fi
  if [ "$(git -C "$folder" rev-parse -q --verify HEAD || true)" != "$commit" ]; then
    git -C "$folder" fetch -q --depth 1 origin "$commit"
    git -C "$folder" -c advice.detachedHead=false checkout -q FETCH_HEAD
  fi
  for path in $skip; do ignore+=(--ignore "$path"); done
  "$canopy/.venv/bin/canopy" scan "$folder" --out "$place/graphs/$name" "${ignore[@]}" >"$place/$name.log" 2>&1 ||
    { echo "$name: canopy couldn't scan it"; tail -n 5 "$place/$name.log"; return 1; }
}

running=()
for project in "${projects[@]}"; do scan "$project" & running+=($!); done
failed=0
for pid in "${running[@]}"; do wait "$pid" || failed=1; done
[ $failed -eq 0 ] || exit 1

cargo build -q --release --manifest-path "$root/venation/Cargo.toml"
cd "$place/graphs"
"$root/venation/target/release/venation" check */graph.json
