#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
if grep -Enrw "sorry|admit|axiom|unsafe|opaque|native_decide" FirstJump Client.lean;then exit 1;fi
mkdir -p build/FirstJump/Internal/Shifted build/replay
for n in Selection Recurrence Record FinitePairs FinitePrice Fubini Adjoin Density Simulator Minimum Projection Random Charts ChartCode Present Programs Condition SelectFamily Paid Strict Graph Decode Fields Endpoint Tail Canonical Rectangles Receiver Fair Raise IV ''; do
  f=FirstJump/Internal/Shifted
  if test -n "$n"; then f="$f/$n"; fi
  echo "$f"
  lean -j2 -DwarningAsError=true -o "build/$f.olean" "$f.lean"
done
find build/FirstJump/Internal -name '*.olean' | LC_ALL=C sort | xargs sha256sum >build/replay/Objects.sha256
if test -e receipts/Objects.sha256; then diff -u receipts/Objects.sha256 build/replay/Objects.sha256; fi
