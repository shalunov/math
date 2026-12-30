#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
(cd "$RROOT"; make -j2 -f StrictStock.mk build/IUYuOrbitCover.olean)
mkdir -p build/FirstJump/Shifted
cd deps/FirstJump-Shifted
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c sources.sha256
(cd "$RROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Shifted/receipts/Stock.sha256")
for name in /Game /Adjoin /Lex /Names /Projection /Common /Decode /Rows /Density /Condition /Selection /Oracle /Degrees /Simulation /Clipping '' /FromTransfer; do
  path=FirstJump/Shifted"$name"
  echo "$path"
  lean -j2 -DwarningAsError=true -o "$FJROOT/build/$path.olean" "$path.lean"
done
(cd "$FJROOT"; sha256sum --quiet -c deps/FirstJump-Shifted/receipts/Objects.sha256)
