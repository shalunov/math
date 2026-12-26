#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${BUILD:?absolute build root}" "${EXTRA:?mathlib LEAN_PATH}" "${KERNEL:?absolute path to published 842-internal/checks/Kernel.lean}"
test "$(git hash-object "$KERNEL")" = 581a5c5d2d6cb11992d9aa5bf592b569f0c14e13
export LEAN_PATH="$BUILD/out:$BUILD/dep:$EXTRA"
mkdir -p "$BUILD/results"
strict=(lean --trust=0 -j2 -s131072 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
for a in Audit843 Axioms843; do
  {
    echo "${strict[*]} $a.lean"
    sha256sum "$a.lean"
    "${strict[@]}" "$a.lean"
    echo "exit=0 $a"
  } > "$BUILD/results/$a.log" 2>&1
done
mapfile -t names < <(awk '$2=="theorem" {print $3}' declarations.tsv)
{
  echo "${strict[*]} --run Kernel.lean Endpoint843 ${names[*]}"
  echo "Kernel.lean git blob $(git hash-object "$KERNEL")"
  "${strict[@]}" --run "$KERNEL" Endpoint843 "${names[@]}"
  echo 'exit=0 named kernel'
} > "$BUILD/results/kernel.log" 2>&1
test "$(grep -c '^PASS ' "$BUILD/results/kernel.log")" -eq "${#names[@]}"
grep '^PASS IU843FO.printed_bounding_8_4_3 ' "$BUILD/results/kernel.log"
