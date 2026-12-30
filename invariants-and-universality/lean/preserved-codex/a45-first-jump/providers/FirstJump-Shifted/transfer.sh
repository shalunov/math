#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
TRANSFER="${TRANSFER:-$SHIFTED/../incoming/transfer}"
mkdir -p "$SHIFTED/build/FirstJump/Transfer"
(cd "$A43"; sha256sum --quiet -c "$TRANSFER/receipts/Providers.sha256")
(cd "$SHIFTED/build"; sha256sum --quiet -c "$TRANSFER/receipts/Minima.sha256")
cd "$TRANSFER"
echo 'f53a1991bfd89ddc6181f2f369569a9d383c1e9b77fddfb894a3ce634d3e0ef6  SHA256SUMS' | sha256sum --quiet -c -
sha256sum --quiet -c SHA256SUMS
for name in FirstJump/Transfer/{Cover,Comparison,Windows,Distribution,Dyadic,Rational,Tape,Names,Effective,Interpolation} FirstJump/Transfer; do
  echo "Checking $name"
  lean -j2 -DwarningAsError=true -o "$SHIFTED/build/$name.olean" "$name.lean"
done
cd "$SHIFTED/build"
sha256sum --quiet -c "$TRANSFER/receipts/Objects.sha256"
