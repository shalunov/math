#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/final:$PWD/public"
sha256sum -c sources.sha256
while read -r m; do
  grep -Fxq "PASS $m $(sha256sum "$m.lean"|cut -c1-64) $(sha256sum "final/$m.olean"|cut -c1-64)" reports/strict.txt
done < new-order.txt
python3 audit.py
lean -t0 -DwarningAsError=true Audit.lean >reports/axioms.txt 2>&1
python3 - <<'PY'
import pathlib as p
log=p.Path('reports/axioms.txt').read_text().splitlines()
mods=[s.split()[1] for s in log if s.startswith("MODULE ")]
want=[s.split()[0] for s in p.Path('order.tsv').read_text().splitlines()[1:]]+p.Path("new-order.txt").read_text().splitlines()
assert sorted(mods)==sorted(want)
audit=[s for s in log if s.startswith("AUDITED ")]
for m in p.Path('new-order.txt').read_text().splitlines():assert any(t.startswith('AUDITED '+m+' ') for t in audit)
print('AUDIT PASS',len(audit),'kernel declarations',sum(t.startswith("OWN ") for t in log),'source names',sum("depends on axioms" in t for t in log),'axiom lists')
PY
