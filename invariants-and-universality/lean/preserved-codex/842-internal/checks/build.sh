#!/bin/bash
set -eu
root=$1
dir=$2
mkdir -p "$dir"
export LEAN_PATH="$dir:$3"
lean --version
python3 checks/order.py "$root" >"$dir/order.tsv"
while IFS=$'\t' read -r m sum imports
do
  test "$(sha256sum "$m.lean"|cut -d' ' -f1)" = "$sum"
  echo "MODULE $m SHA256 $sum IMPORTS $imports"
  echo "lean -t0 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o $dir/$m.olean $m.lean"
  lean -t0 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$dir/$m.olean" "$m.lean"
  echo "$sum" > "$dir/$m.sha"
  echo "PASS $m"
done <"$dir/order.tsv"
