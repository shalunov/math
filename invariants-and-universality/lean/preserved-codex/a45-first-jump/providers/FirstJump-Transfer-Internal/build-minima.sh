#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="${OUT:-recheck}"
obj="$PWD/$out/oleans"
mkdir -p "$obj/FirstJump/Minima/Internal"
: "${MINIMA:?Set MINIMA to the absolute path to the private FirstJump-Minima-Internal archive after extraction}"
cd "$MINIMA"
echo 'd9ea96475c350de792cdb45e0ea7e28a87256c4d10033e15f75d4f2ec7560dc9  SHA256SUMS.original' | sha256sum -c -
sha256sum --quiet -c SHA256SUMS
for mod in FirstJump/Minima/Internal/{Basic,Null,Presentation,Split,Count,Pair,Sections,Random,Rank,Approximation,Jump,Chain} FirstJump/Minima/Internal; do
  lean -j2 -DwarningAsError=true -o "$obj/$mod.olean" "$mod.lean"
  echo "OK $mod"
done
sed -n 's@  build/FirstJump/@  FirstJump/@p' evidence/Objects.sha256 > "$obj/../Minima.sha256"
(cd "$obj"; sha256sum --quiet -c ../Minima.sha256)
