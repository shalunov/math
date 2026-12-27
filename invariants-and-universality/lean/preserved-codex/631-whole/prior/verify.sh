#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
cd "$(dirname "$0")"
mkdir -p receipts
exec > receipts/run.log 2>&1
set -x
lean --version
lean --githash
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
cd src
export LEAN_PATH="$PWD:$LEAN_PATH"
sha256sum *.lean
while IFS=$'\t' read -r rev blob path; do
  test "$(git hash-object "${path##*/}")" = "$blob"
done < ../sources.tsv
opts=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
modules=(IU631Base IU631Code IU631Maps IU631Read IU631Pad IU631Recipe IU631Positive IU631Mixed IU631Omit IU631Retain IU631Sequence IU631Discard IU631Transfer IU631Omega IU631Scope)
for module in JPCube IUCantorHaarPrefixDifferentiationStock IUActualGroundForcing IUGroundBase IUMembership IUCore IU823Ground IU823Logic IU823Nums IU823Iter IU823Sets IU823Relations IU634Charts IU634Inputs IU634Bank IU634Stages IU634Limit IU634SimultaneousThinning "${modules[@]}"; do
  lean "${opts[@]}" -o "$module.olean" "$module.lean"
done
lean "${opts[@]}" Check631.lean > ../receipts/import.log 2>&1
leanchecker --verbose "${modules[@]}" > ../receipts/kernel.log 2>&1
echo 'All named modules replayed, exit 0'
