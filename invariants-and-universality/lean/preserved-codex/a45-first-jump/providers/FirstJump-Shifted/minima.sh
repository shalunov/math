#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
MINIMA="${MINIMA:-$SHIFTED/../incoming/minima}"
mkdir -p "$SHIFTED/build/FirstJump/Minima"
(cd "$A43"; sha256sum --quiet -c "$MINIMA/ProviderObjects.sha256")
cd "$MINIMA"
echo '2bbda0dfba6c7da96d33cc940c5e04fd14e35430429e703397568600d234f892  SHA256SUMS' | sha256sum --quiet -c -
sha256sum --quiet -c SHA256SUMS
for name in FirstJump/Minima/{Basic,Compact,LeftCE,Jump,Positive,Sections,Pair,UniversalJoint,Chain} FirstJump/Minima; do
  echo "Checking $name"
  lean -j2 -DwarningAsError=true -o "$SHIFTED/build/$name.olean" "$name.lean"
done
cd "$SHIFTED"
grep 'build/FirstJump/' "$MINIMA/evidence/Objects.sha256" | sha256sum --quiet -c -
