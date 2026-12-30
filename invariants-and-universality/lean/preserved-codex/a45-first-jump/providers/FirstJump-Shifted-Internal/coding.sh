#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p "$R/build/FirstJump/Coding/Internal" "$R/build/coding"
cp -a "$R/../FirstJump-Coding-Internal/." "$R/build/coding/"
cd "$R/build/coding"
sha256sum --quiet -c internal/evidence/Sources.sha256
for n in Degree Vertex Words History State Sums Grid Weak Energy Node Choice Drift Conditional Summable Filtration '';do
  f="FirstJump/Coding/Internal"
  if test -n "$n";then f="$f/$n";fi
  echo "$f"
  lean -j2 -DwarningAsError=true -o "$R/build/$f.olean" "$f.lean"
done
cd "$R"
grep 'build/FirstJump/' build/coding/internal/evidence/Objects.sha256 | sha256sum --quiet -c -
cd "$R/build/majorants"
for n in InternalGrid InternalCoding;do
  f="FirstJump/Majorants/$n"
  echo "$f"
  lean -j2 -DwarningAsError=true -o "$R/build/$f.olean" "$f.lean"
done
cd "$R"
grep 'build/FirstJump/Majorants/' build/majorants/evidence/Objects.sha256 | sha256sum --quiet -c -
