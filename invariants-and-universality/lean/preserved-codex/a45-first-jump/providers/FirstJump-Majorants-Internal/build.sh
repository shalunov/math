#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$ROOT"
mkdir -p build/FirstJump/Majorants build/receipt
lean --version | tee build/receipt/Lean.txt
grep -Fq eb6cafb7290e8bd5f2937522d8d804f58f02bafc build/receipt/Lean.txt
sha256sum --quiet -c sources.sha256
(cd "$FIRSTJUMP_BOOK" && sha256sum --quiet -c "$ROOT/evidence/Providers.sha256")
sed "s@  build/@  $FIRSTJUMP_PROVIDERS/@" evidence/ProviderObjects.sha256 | sha256sum --quiet -c -
if [[ "${1:-all}" != core ]]; then
  mkdir -p build/vendor/FirstJump-Coding-Internal
  cp -a "${FJM_CODING_SOURCE:-$ROOT/../FirstJump-Coding-Internal}/." build/vendor/FirstJump-Coding-Internal/
  test ! -L build/FirstJump/Coding
  mkdir -p build/FirstJump/Coding/Internal
  dest="$ROOT/build"
  (cd build/vendor/FirstJump-Coding-Internal
   sha256sum --quiet -c internal/evidence/Sources.sha256
   for name in /Degree /Vertex /Words /History /State /Sums /Grid /Weak /Energy /Node /Choice /Drift /Conditional /Summable /Filtration ''; do
     path=FirstJump/Coding/Internal"$name"
     lean -j2 -DwarningAsError=true -o "$dest/$path.olean" "$path.lean"
   done
   lean -j2 -DwarningAsError=true internal/Receiver.lean >"$dest/Receiver.txt"
   cmp "$dest/Receiver.txt" internal/evidence/Receiver.txt
   sed "s@  build/@  $dest/@" internal/evidence/Objects.sha256 | sha256sum --quiet -c -)
fi
while IFS= read -r name; do
  if [[ "${1:-all}" = core && "$name" = InternalGrid ]]; then break; fi
  path="FirstJump/Majorants/$name"
  echo "Checking $path"
  lean -j2 -DwarningAsError=true -o "build/$path.olean" "$path.lean"
done < modules
if [[ "${1:-all}" != core ]]; then lean -j2 -DwarningAsError=true Receiver.lean >build/receipt/Receiver.txt; fi
sha256sum build/FirstJump/Majorants/*.olean >build/receipt/Objects.sha256
