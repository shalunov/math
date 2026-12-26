#!/bin/bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "$root"
pub="$1"
build="$2"
strict=(--trust=0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
echo lean "${strict[@]}" Audit844.lean
lean "${strict[@]}" Audit844.lean | tee "$build/axioms.log"
echo "exit=0 lean Audit844"
mapfile -t names < <(awk '$2=="theorem" {print $3}' declarations.tsv)
names+=(IU842.printed_internal_raw_comparisons_8_4_2)
echo lean "${strict[@]}" --run "$pub/checks/Kernel.lean" IU844PosPart "${names[@]}"
lean "${strict[@]}" --run "$pub/checks/Kernel.lean" IU844PosPart "${names[@]}" | tee "$build/kernel.log"
echo "exit=0 named fresh kernel"
python3 verify.py "$build/axioms.log" "$build/kernel.log"
