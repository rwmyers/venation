#!/usr/bin/env bash
# Builds the saved-view rules as WebAssembly, and copies the file to OUT.
# The compiler is the pinned one in .tools/, so the same source gives the same file.
#
#     tools/build-wasm.sh ~/src/canopy/web/src/venation.wasm
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/versions.sh"
export RUSTUP_HOME=$root/.tools/rustup
export PATH=${CARGO_HOME:-$HOME/.cargo}/bin:$PATH
export RUSTFLAGS="--remap-path-prefix=$root=venation --remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=cargo"
target=wasm32-unknown-unknown
rustup toolchain list | grep -q "$CHARON_RUST" ||
  rustup toolchain install "$CHARON_RUST" --profile minimal --no-self-update
rustup --quiet target add --toolchain "$CHARON_RUST" $target
cd "$root/wasm"
cargo "+$CHARON_RUST" build -q --release --locked --target $target
cp target/$target/release/venation_wasm.wasm "$1"
echo "$1: $(wc -c <"$1") bytes"
