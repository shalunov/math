#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p "$R/build/FirstJump/Majorants" "$R/build/majorants"
cp -a "$R/../FirstJump-Majorants-Internal/." "$R/build/majorants/"
cd "$R/build/majorants"
echo "db3430c0f1aaa3878a85bd4fe69c3105d2a97cb403bf8ce437dd59951221cab1  SHA256SUMS.original" | sha256sum --quiet -c -
sha256sum --quiet -c SHA256SUMS
(cd "$RROOT";sha256sum --quiet -c "$R/build/majorants/evidence/ProviderObjects.sha256")
while read -r n;do
  if test "$n" = InternalGrid; then break;fi
  f="FirstJump/Majorants/$n"
  echo "$f"
  lean -j2 -DwarningAsError=true -o "$R/build/$f.olean" "$f.lean"
done < modules
cd "$R"
grep 'build/FirstJump/Majorants/' build/majorants/evidence/Objects.sha256 | grep -vE 'Internal(Grid|Coding)' | sha256sum --quiet -c -
