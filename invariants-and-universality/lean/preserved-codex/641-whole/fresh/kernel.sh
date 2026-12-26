#!/bin/bash
set -euo pipefail
source env.sh
export LEAN_PATH="$PWD/fresh/build:$PWD/next/build:$LEAN_PATH"
export LEAN_NUM_THREADS=1
for mod in "$@"; do
  (
    set -ex
    leanchecker -v "$mod" || exit $?
    echo "kernel replay exit 0 for $mod"
  ) > "fresh/log/$mod-kernel.txt" 2>&1 || { tail -20 "fresh/log/$mod-kernel.txt"; exit 1; }
  tail -1 "fresh/log/$mod-kernel.txt"
done
