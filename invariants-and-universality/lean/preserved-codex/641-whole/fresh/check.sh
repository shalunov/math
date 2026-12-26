#!/bin/bash
set -euo pipefail
source env.sh
export LEAN_PATH="$PWD/fresh/build:$PWD/next/build:$LEAN_PATH"
export LEAN_NUM_THREADS=1
for mod in "$@"; do
  (
    set -ex
    lean --version
    lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --root=fresh/src -o "fresh/build/$mod.olean" "fresh/src/$mod.lean" || exit $?
    echo "strict compiler exit 0 for $mod"
  ) > "fresh/log/$mod-strict.txt" 2>&1 || { tail -100 "fresh/log/$mod-strict.txt"; exit 1; }
  tail -1 "fresh/log/$mod-strict.txt"
done
