#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
lean --version | grep -F '4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
mkdir -p obj
export LEAN_PATH=$PWD/obj
(cd base && sha256sum -c ../checks/base.sha256)
for dir in base src; do
  list=base.txt
  if [[ $dir == src ]]; then list=changed.txt; fi
  while read -r name; do
    echo "Compile $name"
    lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$dir" -o "obj/$name.olean" "$dir/$name.lean"
  done < "$list"
done
