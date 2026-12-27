#!/usr/bin/env bash
# Compares the Rust that follows names, venation/src/lookup.rs, with its Lean model on made-up
# programs. COUNT is how many programs. Run ./prove first, because it builds the model.
#
#     tools/compare-lookup.sh [COUNT] [SEED]
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
export PATH=${CARGO_HOME:-$HOME/.cargo}/bin:$PATH
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo run -q --release --manifest-path "$root/venation/Cargo.toml" --example random_lookup -- \
  "${1:-20000}" "${2:-1}" >"$work/asked.json"
cd "$work"
"$root/lean/.lake/build/bin/replay" asked.json
