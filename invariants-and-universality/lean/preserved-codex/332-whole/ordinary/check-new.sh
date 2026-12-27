#!/bin/bash
set -euo pipefail
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
: "${LEAN_PATH:?Set absolute paths to the pinned stock and the prepared old imports}"
sha256sum --quiet -c SHA256SUMS
src="$PWD/actual"
out=$(mktemp -d)
printf 'New object directory %s\n' "$out"
export LEAN_PATH="$out:$LEAN_PATH" LEAN_NUM_THREADS=1
flags=(--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
mods=(CountPad CountPred CountMixed CountOrdinary)
cd "$src"
for name in "${mods[@]}"; do
  lean "${flags[@]}" -o "$out/$name.olean" "$name.lean"
done
cd "$out"
lean "${flags[@]}" --run "$src/ReplayActual.lean"
leanchecker -v "${mods[@]}"
lean "${flags[@]}" "$src/AxiomsActual.lean"
