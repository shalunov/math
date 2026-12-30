#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p "$R/build/FirstJump/Minima/Internal" "$R/build/minima"
cp -a "$R/../FirstJump-Minima-Internal/." "$R/build/minima/"
cd "$R/build/minima"
echo "d9ea96475c350de792cdb45e0ea7e28a87256c4d10033e15f75d4f2ec7560dc9  SHA256SUMS.original" | sha256sum --quiet -c -
sha256sum --quiet -c SHA256SUMS
for n in Basic Null Presentation Split Count Pair Sections Random Rank Approximation Jump Chain '';do
  f=FirstJump/Minima/Internal
  if test -n "$n"; then f="$f/$n";fi
  echo "$f"
  lean -j2 -DwarningAsError=true -o "$R/build/$f.olean" "$f.lean"
done
cd "$R"
grep 'build/FirstJump/' build/minima/evidence/Objects.sha256 | sha256sum --quiet -c -
