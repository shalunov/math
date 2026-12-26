#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS >/dev/null
lean --version
test "$(lean -g)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
export LEAN_NUM_THREADS=1
flags=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
out=$(mktemp -d "$PWD/replay.XXXXXXXX")
cache="${IU633_CACHE:-$PWD/cache}"
mkdir -p "$cache"
export LEAN_PATH="$out:$cache"
while read -r m; do
 if [[ ! -f "$cache/$m.olean" ]]; then
   lean -j1 -R frozen -o "$cache/$m.olean" "frozen/$m.lean"
 fi
done <evidence/frozen.txt
mapfile -t names <evidence/order.txt
for m in "${names[@]}"; do
  lean "${flags[@]}" -R src -o "$out/$m.olean" "src/$m.lean"
  echo "$m strict exit $?"
done
leanchecker --verbose "${names[@]}"
lean "${flags[@]}" -R check -o "$out/Crosswalk.olean" check/Crosswalk.lean >"$out/crosswalk.log"
leanchecker --verbose Crosswalk
lean "${flags[@]}" check/Axioms.lean >"$out/axioms.log"
cmp evidence/axioms.log "$out/axioms.log"
cmp evidence/crosswalk.log "$out/crosswalk.log"
echo 'Endpoint, typed crosswalk and named axioms verified.'
