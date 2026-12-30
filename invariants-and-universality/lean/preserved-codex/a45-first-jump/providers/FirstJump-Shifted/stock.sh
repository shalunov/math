#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
cd "$A43"
echo "6946f591cb7ca129a9790bd2246f80755bacb4f750c8e22fe6ec6679b790232b  SHA256SUMS" | sha256sum --quiet -c -
sha256sum --quiet -c SHA256SUMS
python3 prepare.py --stock
export LEAN_NUM_THREADS=2
mkdir -p build/RR logs/final logs/replay
python3 - <<'PY' > logs/Shifted.mk
from pathlib import Path
import re
print('include StrictStock.mk')
for f in Path('RR').glob('*.lean'):
    if f.stem.startswith('Model'): continue
    print('build/'+str(f.with_suffix('.olean'))+': '+str(f)+' '+' '.join('build/'+name.replace('.','/')+'.olean' for name in re.findall(r'^import ([\w.]+)',f.read_text(),re.M) if not name.startswith('Mathlib')))
    print('\t@echo '+str(f)+'; lean -j2 -DwarningAsError=true -o $@ $< >logs/final/'+f.stem+'.log 2>&1 || { cat logs/final/'+f.stem+'.log; exit 1; }')
PY
make -j3 -f logs/Shifted.mk build/RR/Cone.olean build/RR/Binary.olean build/RR/Recovery.olean build/IUYuOrbitCover.olean build/RR/Jump.olean
sha256sum --quiet -c "$SHIFTED/receipts/Stock.sha256"
