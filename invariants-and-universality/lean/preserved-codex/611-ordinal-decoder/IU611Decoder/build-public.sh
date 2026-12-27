#!/usr/bin/env bash
set -euo pipefail
base=$(realpath "${1:?Directory of verified IU611 objects}")
out=$(realpath -m "${2:?New output directory}")
cd "$(dirname "$0")"
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum --quiet -c Inputs.sha256
mkdir "$out"
export LEAN_PATH="$out:$base" LEAN_NUM_THREADS=1
while read -r m; do
  lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -R public -o "$out/$m.olean" "public/$m.lean"
done < Public.txt
