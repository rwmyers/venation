#!/usr/bin/env bash
# Fetches the pinned proof tools into .tools/, about 13 GB. Nothing goes anywhere else.
# It needs rustup, curl and git, and is for Linux on x86-64.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/tools/versions.sh"
tools=$root/.tools
mkdir -p "$tools/dl"

# fetch URL FILE SHA256
fetch() {
  if ! echo "$3  $tools/dl/$2" | sha256sum -c --status >/dev/null 2>&1; then
    curl -fL --no-progress-meter --connect-timeout 20 --speed-limit 10000 --speed-time 20 \
      --retry 5 --retry-all-errors -o "$tools/dl/$2" "$1"
    echo "$3  $tools/dl/$2" | sha256sum -c --quiet
  fi
}

aeneas() {
  [ -f "$tools/aeneas/.done-$AENEAS_COMMIT" ] && return
  fetch "https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_TAG/aeneas-linux-x86_64.tar.gz" \
    aeneas.tar.gz "$AENEAS_SHA256"
  mkdir -p "$tools/aeneas"
  tar xzf "$tools/dl/aeneas.tar.gz" -C "$tools/aeneas"
  touch "$tools/aeneas/.done-$AENEAS_COMMIT"
}

rust() {
  RUSTUP_HOME="$tools/rustup" rustup toolchain install "$CHARON_RUST" --profile minimal \
    -c rustc-dev,llvm-tools,rust-src,miri --no-self-update
}

lean() {
  fetch "https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz" \
    elan.tar.gz "$ELAN_SHA256"
  export ELAN_HOME="$tools/elan"
  if [ ! -x "$ELAN_HOME/bin/lake" ]; then
    mkdir -p "$tools/dl/elan"
    tar xzf "$tools/dl/elan.tar.gz" -C "$tools/dl/elan"
    "$tools/dl/elan/elan-init" -y --no-modify-path --default-toolchain none
  fi
  "$ELAN_HOME/bin/elan" toolchain list | grep -q "${LEAN#*:}" ||
    "$ELAN_HOME/bin/elan" toolchain install "$LEAN"
}

# They don't depend on each other.
aeneas & a=$!
rust & r=$!
lean & l=$!
wait $a; wait $r; wait $l

# Aeneas's Lean library needs Mathlib. This fetches it already built, at the version that
# verify/lake-manifest.json pins.
export ELAN_HOME=$tools/elan MATHLIB_CACHE_DIR=$tools/mathlib-cache
export PATH=$ELAN_HOME/bin:$PATH
(cd "$root/verify" && lake exe cache get)
echo "Tools are in $tools"
