#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
cd "$(dirname "$0")"
exec > receipts/rows.log 2>&1
set -x
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
cd src
export LEAN_PATH="$PWD:$LEAN_PATH"
sha256sum *.lean
opts=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean "${opts[@]}" -o IU631Rows.olean IU631Rows.lean
lean "${opts[@]}" CheckRows.lean
leanchecker --verbose IU631Rows
echo 'Rows module replayed, exit 0'
