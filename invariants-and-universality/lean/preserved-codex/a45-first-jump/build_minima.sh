#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p build/FirstJump/Minima
cd deps/FirstJump-Minima
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT"; sha256sum --quiet -c "$DROOT/FirstJump-Minima/ProviderObjects.sha256")
for mod in FirstJump.Minima.{Basic,Compact,LeftCE,Jump,Positive,Sections,Pair,UniversalJoint,Chain} FirstJump.Minima MinimaCheck; do
  path=${mod//./\/}
  echo "$path"
  lean -j2 -DwarningAsError=true -o "$FJROOT/build/$path.olean" "$path.lean"
done
(cd "$FJROOT"; sha256sum --quiet -c deps/FirstJump-Minima/evidence/Objects.sha256)
