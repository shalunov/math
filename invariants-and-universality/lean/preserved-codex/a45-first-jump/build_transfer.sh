#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p build/FirstJump/Transfer
cd deps/FirstJump-Transfer
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Transfer/receipts/Providers.sha256")
(cd "$FJROOT/build"; sha256sum --quiet -c "$DROOT/FirstJump-Transfer/receipts/Minima.sha256")
for name in /Cover /Comparison /Windows /Distribution /Dyadic /Rational /Tape /Names /Effective /Interpolation ''; do
  path=FirstJump/Transfer"$name"
  echo "$path"
  lean -j2 -DwarningAsError=true -o "$FJROOT/build/$path.olean" "$path.lean"
done
(cd "$FJROOT/build"; sha256sum --quiet -c "$DROOT/FirstJump-Transfer/receipts/Objects.sha256")
