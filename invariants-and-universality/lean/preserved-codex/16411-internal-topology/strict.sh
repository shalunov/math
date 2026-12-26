#!/usr/bin/env bash
# LEAN_PATH must already contain the pinned upstream modules.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:?absolute output path}
[[ "$out" = /* ]]
mkdir -p "$out/obj" "$out/receipts"
export LEAN_PATH="$out/obj:${LEAN_PATH:?missing pinned dependencies}"
flags=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
{
  lean --version
  test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
  sha256sum modules.txt theorems.txt Inspect.lean Kernel.lean
  while read -r m; do
    sha256sum "$m.lean"
    echo "lean ${flags[*]} -o obj/$m.olean $m.lean"
    lean "${flags[@]}" -o "$out/obj/$m.olean" "$m.lean"
    (cd "$out" && sha256sum "obj/$m.olean")
    echo "PASS strict $m"
  done < modules.txt
  echo "lean ${flags[*]} Inspect.lean"
  lean "${flags[@]}" Inspect.lean > "$out/receipts/axioms.log"
  (cd "$out" && sha256sum receipts/axioms.log)
  echo "PASS strict Inspect"
} 2>&1 | tee "$out/receipts/strict.log"
{
  sha256sum Kernel.lean
  (cd "$out" && sha256sum obj/*.olean)
  echo "lean ${flags[*]} --run Kernel.lean"
  lean "${flags[@]}" --run Kernel.lean
} 2>&1 | tee "$out/receipts/named-kernel.log"
