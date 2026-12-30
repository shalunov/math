#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p "$R/build/FirstJump/Transfer/Internal" "$R/build/transfer"
cp -a "$R/../FirstJump-Transfer-Internal/." "$R/build/transfer/"
cd "$R/build/transfer"
echo "359186bef9e30258d6b779272b8eca2c0a6abad2b56590b619d496e3b3e48bab  SHA256SUMS.original" | sha256sum --quiet -c -
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT";sha256sum --quiet -c "$R/build/transfer/receipts/Providers.sha256")
for n in Arithmetic Intervals Cover Greedy Effective Threshold Transport Mesh Clock Bad Grid Charges Mass Hit Tests Affine Interpolate Search Rational Limits Round Provider Trace Metric Continuity Endpoint '';do
  f="FirstJump/Transfer/Internal"
  if test -n "$n"; then f="$f/$n"; fi
  echo "$f"
  lean -j2 -DwarningAsError=true -o "$R/build/$f.olean" "$f.lean"
done
cd "$R/build"
grep 'FirstJump/Transfer/' transfer/receipts/Objects.sha256 | sha256sum --quiet -c -
