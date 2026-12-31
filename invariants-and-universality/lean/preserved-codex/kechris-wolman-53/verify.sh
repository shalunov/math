#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/objects:${LEAN_PATH:?include the compiled book and Mathlib roots}"
mkdir -p objects/KW53 receipts
lean --version > receipts/Lean.txt
lean -j2 -DwarningAsError=true Smoke.lean > receipts/Smoke.txt
for m in Fields Rows Problem; do
  lean -j2 -DwarningAsError=true -o "objects/KW53/$m.olean" "KW53/$m.lean"
done
lean -j2 -DwarningAsError=true Check.lean > receipts/Client.txt
python3 - <<'PY'
from pathlib import Path
import re
keys = re.findall(r'^#print axioms (\S+)', Path('Check.lean').read_text(), re.M)
output = Path('receipts/Client.txt').read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",output)
assert len(keys) == len(reports) == 25
for key,(name,ax) in zip(keys,reports):
    assert name == key or name.endswith('.'+key), (name,key)
    assert {x.strip() for x in ax.split(',')} <= {'propext','Classical.choice','Quot.sound'}, (name,ax)
print(len(keys),'stock-only reports')
PY
: >receipts/Kernel.txt
for m in Fields Rows Problem; do
  leanchecker --verbose "KW53.$m" 2>&1 | tee -a receipts/Kernel.txt
  grep -Fxq "replaying KW53.$m" receipts/Kernel.txt
  echo "PASS KW53.$m" | tee -a receipts/Kernel.txt
done
sha256sum objects/KW53/*.olean > receipts/Objects.sha256
sha256sum KW53/*.lean Check.lean Smoke.lean > receipts/Sources.sha256
