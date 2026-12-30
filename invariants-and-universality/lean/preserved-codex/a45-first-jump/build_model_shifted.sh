#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_PATH="$FJROOT/build:$RROOT/build"
sha256sum --quiet -c provider-sources.sha256
mkdir -p deps/FirstJump-Shifted-Internal
cp -a providers/FirstJump-Shifted-Internal/. deps/FirstJump-Shifted-Internal/
mkdir -p build/FirstJump/Internal/Shifted build/model-providers
cd deps/FirstJump-Shifted-Internal
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Shifted-Internal/receipts/Providers.sha256")
(cd "$FJROOT"; sha256sum --quiet -c "$DROOT"/FirstJump-Shifted-Internal/receipts/{Coding,Majorants,Minima,Transfer}.sha256)
for n in Selection Recurrence Record FinitePairs FinitePrice Fubini Adjoin Density Simulator Minimum Projection Random Charts ChartCode Present Programs Condition SelectFamily Paid Strict Graph Decode Fields Endpoint Tail Canonical Rectangles Receiver Fair Raise IV ''; do
  f=FirstJump/Internal/Shifted
  if test -n "$n"; then f="$f/$n"; fi
  echo "$f"
  lean -j2 -DwarningAsError=true -o "$FJROOT/build/$f.olean" "$f.lean"
done
(cd "$FJROOT"; sha256sum --quiet -c deps/FirstJump-Shifted-Internal/receipts/Objects.sha256)
lean -j2 -DwarningAsError=true Client.lean >"$FJROOT/build/model-providers/ShiftedCheck.txt"
cmp "$FJROOT/build/model-providers/ShiftedCheck.txt" receipts/Client.txt
