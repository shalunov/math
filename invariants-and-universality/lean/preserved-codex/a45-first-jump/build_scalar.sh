#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p build/FirstJump/Scalar
cd deps/FirstJump-Scalar
(cd "$DROOT/mathlib"; lake exe cache get $(grep -h "^import Mathlib" "$DROOT"/FirstJump-Scalar/FirstJump/Scalar/*.lean | cut -d" " -f2 | sort -u))
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT"; sha256sum --quiet -c "$FJROOT/deps/FirstJump-Scalar/evidence/PublicObjects.sha256")
for name in /Polynomial /Volume /Grid /Binary /Moving /Tests /Certificate /Graph /Projection /Minimum /Support '' /Receipt; do
  path=FirstJump/Scalar"$name"
  echo "$path"
  lean -DwarningAsError=true -o "$FJROOT/build/$path.olean" "$path.lean"
done
(cd "$FJROOT/build"; sha256sum --quiet -c ../deps/FirstJump-Scalar/evidence/Objects.sha256)
