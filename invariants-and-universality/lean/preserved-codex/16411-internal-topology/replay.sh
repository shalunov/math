#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=${1:?absolute output path}
[[ "$out" = /* ]]
export LEAN_PATH="$out/obj:${LEAN_PATH:?supply the pinned dependencies}"
export LEAN_NUM_THREADS=1
{
  lean --version
  (cd "$out" && sha256sum obj/*.olean)
  mapfile -t mods < modules.txt
  for kernel in leanchecker leanchecker-paranoid; do
    echo "$kernel -v ${mods[*]}"
    "$kernel" -v "${mods[@]}"
    echo "PASS $kernel ${mods[*]}"
  done
} 2>&1 | tee "$out/receipts/replay.log"
