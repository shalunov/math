#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
cd pfj
mkdir -p receipts ../scratch
out=../scratch/proof.ndjson
read -ra modules <modules.txt
mapfile -t names <named.txt
printf '%s\n' "${modules[@]/#/import PFJ.}" >Audit.lean
printf '#print axioms %s\n' "${names[@]}" >>Audit.lean
lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Audit.lean >receipts/axioms.txt
leanexport "${modules[@]/#/PFJ.}" -- "${names[@]}" >"$out"
python3 verify.py |tee receipts/roots.txt
(
  leanchecker --from-export "$out" > receipts/kernel.txt 2>&1
  echo 'leanchecker exit 0' >>receipts/kernel.txt
) & kernel=$!
(
  lean4lean --import "$out" >../scratch/l4l.log 2>&1
  tail -1 ../scratch/l4l.log >receipts/lean4lean.txt
  echo 'lean4lean exit 0' >>receipts/lean4lean.txt
) & independent=$!
(
  nanoda_bin nanoda.json >receipts/nanoda.txt 2>&1
  echo 'nanoda exit 0' >>receipts/nanoda.txt
) & nano=$!
wait "$kernel"
wait "$independent"
wait "$nano"
