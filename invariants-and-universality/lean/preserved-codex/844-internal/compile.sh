#!/bin/bash
set -euo pipefail
src=$1
modules=$2
build=$3
cd "$src"
strict=(--trust=0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
while read -r mod digest deps; do
  echo "$digest  $mod.lean" | sha256sum --check
  echo "Building $mod $digest"
  echo lean "${strict[@]}" -o "$build/$mod.olean" "$mod.lean"
  lean "${strict[@]}" -o "$build/$mod.olean" "$mod.lean"
  echo "exit=0 lean $mod"
done < "$modules"
