#!/usr/bin/env bash
# Optional coexistence check with the separately built ordinary transfer package.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
out="${OUT:-recheck}"
: "${A43:?Set A43 to the absolute path of the public A.4.3 build}"
: "${ORDINARY:?Set ORDINARY to the absolute path of a verified ordinary Transfer build directory containing oleans}"
source "$A43/env.sh"
cd "$root"
mkdir -p "$out/mixed"
for obj in "$ORDINARY/oleans" "$out/oleans"; do
  (cd "$obj"; sha256sum -c --quiet ../Objects.sha256; sha256sum -c --quiet ../Minima.sha256)
  cp -r "$obj/FirstJump" "$out/mixed/"
done
export LEAN_PATH="$PWD/$out/mixed:$LEAN_PATH"
lean -j2 -DwarningAsError=true Mixed.lean > "$out/Mixed.txt"
if [[ "$out" != receipts && -r receipts/Mixed.txt ]]; then cmp receipts/Mixed.txt "$out/Mixed.txt"; fi
