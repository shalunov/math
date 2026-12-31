#!/usr/bin/env bash
# Incremental replay only. No setup, downloads or rebuilds of old dependencies.
set -euo pipefail
cd "$(dirname "$0")"
: "${FJROOT:?Set FJROOT to the already checked A.4.5 workspace}"
FJROOT="$(cd "$FJROOT" && pwd)"
PREDROOT="$(pwd)"
(cd "$FJROOT"; sha256sum --quiet -c "$PREDROOT/external-warm.sha256")
source "$FJROOT/env.sh"
LEAN="$FJROOT/deps/lean/bin/lean"
export LEAN_PATH="$PREDROOT/build:$LEAN_PATH"
sha256sum --quiet -c RELEASE.sha256
while IFS= read -r src; do
  dst="build/${src%.lean}.olean"
  mkdir -p "$(dirname "$dst")"
  "$LEAN" -j2 -DwarningAsError=true -o "$dst" "$src"
done < SOURCE-ORDER.txt
sha256sum --quiet -c original-objects.sha256
while IFS=$'\t' read -r client receipt; do
  mkdir -p build/client-logs
  name="${client//\//_}"
  "$LEAN" -j2 -DwarningAsError=true "$client" >"build/client-logs/$name.txt"
  cmp "$receipt" "build/client-logs/$name.txt"
done < CLIENTS.tsv
echo "Matched 40 new object hashes and all five original named-client logs"
