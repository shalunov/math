#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p build/FirstJump/Majorants build/Gametheory
cd deps/FirstJump-Majorants
sha256sum --quiet -c SHA256SUMS
(cd "$DROOT/mathlib"; lake exe cache get Mathlib)
(cd vendor/Brouwer
for name in Simplex Scarf PathComponents ScarfPath Brouwer Brouwer_product; do
  echo "Gametheory/$name"
  lean -o "$FJROOT/build/Gametheory/$name.olean" "Gametheory/$name.lean"
done)
for name in /Cube /Approximation /Ball /Trim /Constraints /Family /Events /Prefixes '' /Coding; do
  path=FirstJump/Majorants"$name"
  echo "$path"
  lean -DwarningAsError=true -o "$FJROOT/build/$path.olean" "$path.lean"
done
(cd "$FJROOT"
sha256sum --quiet -c deps/FirstJump-Majorants/evidence/Objects.sha256
sed 's@  .coding/build/JPCube@  upstream/build/JPCube@;s@  .coding/build/@  build/@' deps/FirstJump-Majorants/evidence/CodingObjects.sha256 | sha256sum --quiet -c -)
