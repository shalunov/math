#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$(lean -g)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
sha256sum -c SHA256SUMS
python3 - <<'PY'
import os,pathlib,csv,hashlib
roots=[pathlib.Path(x) for x in os.environ['LEAN_PATH'].split(':') if x]
for row in csv.DictReader(open('ownership.tsv'),delimiter='\t'):
    if int(row['seq'])>133:break
    rel=row['module'].replace('.','/')+'.olean'
    f=next((p/rel for p in roots if (p/rel).is_file()),None)
    assert f and hashlib.sha256(f.read_bytes()).hexdigest()==row['olean_sha256'],rel
PY
mkdir recheck
export LEAN_PATH="$PWD/recheck:$LEAN_PATH"
export LEAN_NUM_THREADS=1
strict=(-t0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -Ddebug.skipKernelTC=false)
while read -r name; do
  lean "${strict[@]}" -R src -o "recheck/$name.olean" "src/$name.lean"
  leanchecker -v "$name"
done < order-new.txt
for part in module-audit statements expanded axioms definitions; do
  lean "${strict[@]}" --stdin < "receipts/$part.in" > "recheck/$part.log"
done
