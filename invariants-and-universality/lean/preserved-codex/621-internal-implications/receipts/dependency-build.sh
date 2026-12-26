#!/usr/bin/env bash
set -euo pipefail
base=$(pwd)
export LEAN_PATH="$base/build:$base/../official"
export LEAN_NUM_THREADS=1
cd inputs/IU611
sha256sum -c --quiet Manifest.sha256
cmp src/CohenModel.lean "$base/../CohenModel.lean"
sed -n '2,/^IU611Obstruction$/p' Modules.txt | while read -r m; do
  echo "Required dependency $m"
  lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -R src -o "$base/build/$m.olean" "src/$m.lean"
  awk -v k="$m" -v p="$base/build/" '$1==k {print $2"  src/"k".lean"; print $3"  "p k".olean"}' original/bindings.tsv | sha256sum -c -
done
