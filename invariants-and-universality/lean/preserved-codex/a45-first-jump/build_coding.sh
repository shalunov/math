#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p build/FirstJump/Coding
cd deps/coding
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT"; sha256sum --quiet -c "$FJROOT/deps/coding/evidence/Providers.sha256")
for name in /Hilbert /Analytic /Schedule /Vertex /Fresh /Condition /Tapes /Degree '' /Client; do
  path=FirstJump/Coding"$name"
  echo "$path"
  lean -j2 -DwarningAsError=true -o "$FJROOT/build/$path.olean" "$path.lean"
done
(cd "$FJROOT"; sha256sum --quiet -c deps/coding/evidence/Objects.sha256)
