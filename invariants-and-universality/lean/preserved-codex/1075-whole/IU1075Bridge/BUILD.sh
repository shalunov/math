#!/usr/bin/env bash
# Recheck ONLY the 23 new normal sources against the existing warm objects.
set -euo pipefail
cd "$(dirname "$0")"
test "$(lean -g)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum -c SHA256SUMS
python3 - <<'PY'
import csv,hashlib,os,pathlib
roots=[pathlib.Path(r) for r in os.environ['LEAN_PATH'].split(':') if r]
for r in csv.DictReader(open('ownership.tsv'),delimiter='\t'):
    f=pathlib.Path(r['location'])
    b=f.read_bytes()
    assert hashlib.sha256(b).hexdigest()==r['sha256'],f
    if int(r['seq'])<=110:
        rel=r['module'].replace('.','/')+'.olean'
        obj=next((x/rel for x in roots if (x/rel).is_file()),None)
        assert obj and hashlib.sha256(obj.read_bytes()).hexdigest()==r['olean_sha256'],rel
PY
mkdir recheck
export LEAN_PATH="$PWD/recheck:$LEAN_PATH"
export LEAN_NUM_THREADS=1
strict=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Ddebug.skipKernelTC=false)
while read -r name; do
  lean "${strict[@]}" -R new -o "recheck/$name.olean" "new/$name.lean"
  leanchecker -v "$name"
done < order-new.txt
for report in module-audit statements expanded definitions axioms; do
  lean "${strict[@]}" --stdin < "receipts/$report.in" > "recheck/$report.log"
done
