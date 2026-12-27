#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
mkdir -p obj
export LEAN_PATH=$PWD/obj:${PRECHECKED:-$PWD/../IU4101/obj}
lean --version | grep -F '4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
flags=(-t 0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
while read -r name; do
  echo "lean ${flags[*]} -R src -o obj/$name.olean src/$name.lean"
  lean "${flags[@]}" -R src -o "obj/$name.olean" "src/$name.lean"
  echo "PASS $name"
done < changed.txt
