#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
test ! -f SHA256SUMS || sha256sum --check --quiet SHA256SUMS
python3 - <<'PY'
from pathlib import Path
import hashlib, json, csv
def check(path,blob,sha=None):
    x=Path(path).read_bytes()
    assert hashlib.sha1(b'blob %d\0'%len(x)+x).hexdigest()==blob,path
    if sha: assert hashlib.sha256(x).hexdigest()==sha,path
    print(path,blob,hashlib.sha256(x).hexdigest())
check('pins/Canonical-Equivalences.tex',json.load(open('pins/pins.json'))['git_blob'])
for r in csv.DictReader(open('pins/source-order.tsv'),delimiter='\t'):
    check(r['path'],r['git_blob'],r['source_sha256'])
PY
d="$(mktemp -d)"
export LEAN_PATH="$d"
lean --version | grep 'version 4.35.0,.*eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
echo 'Vendor strict source build'
while read -r m; do
  echo "VENDOR $m"
  (cd vendor && lean -j2 -DwarningAsError=true -o "$d/$m.olean" "$m.lean")
done < pins/dependencies.txt
echo 'New strict source build'
while read -r m; do
  echo "LOCAL $m"
  (cd src && lean -j2 -DwarningAsError=true -DautoImplicit=false -o "$d/$m.olean" "$m.lean")
done < pins/modules.txt
lean -j2 -DwarningAsError=true -DautoImplicit=false checks/Signatures.lean
echo 'Replay only the new modules over the exact public base'
lean -j2 -DwarningAsError=true -DautoImplicit=false --run checks/Replay311.lean pins/modules.txt pins/named.txt
echo 'PASS'
