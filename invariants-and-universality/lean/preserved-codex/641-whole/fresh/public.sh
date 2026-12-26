#!/bin/bash
set -euo pipefail
source env.sh
export LEAN_PATH="$PWD/fresh/build:$PWD/next/build:$LEAN_PATH"
export LEAN_NUM_THREADS=1
while read -r mod; do
  if test ! -f "build/$mod.olean" && test ! -f "fresh/build/$mod.olean"; then
    echo "public $mod"
    lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --root=fresh/public -o "fresh/build/$mod.olean" "fresh/public/$mod.lean"
  fi
done < <(tail -n +2 fresh/providers.tsv | cut -f1)
