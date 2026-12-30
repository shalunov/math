"""Check required declarations and axioms in a Lean 4.35 export."""
import json, sys
from pathlib import Path
wanted = Path(sys.argv[1] if len(sys.argv) > 1 else "targets").read_text().splitlines()
assert len(wanted) == len(set(wanted))
ids, declared, axioms = {0: ''}, {}, set()
with Path(sys.argv[2] if len(sys.argv) > 2 else "build/terms.ndjson").open('rb') as stream:
    for line in stream:
        if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
            continue
        rec = json.loads(line)
        if 'in' in rec:
            part = rec.get('str',rec.get('num'))
            tail = str(part.get('str',part.get('i')))
            ids[rec['in']] = (ids[part['pre']]+'.' if part['pre'] else '') + tail
        elif 'axiom' in rec:
            ax = rec['axiom']
            assert not ax['isUnsafe']
            axioms.add(ids[ax['name']])
        else:
            th = rec['thm']
            n = ids[th['name']]
            if n in wanted:
                assert n not in declared
                declared[n] = tuple(th[k] for k in ('name','type','value'))
assert axioms == {'propext','Classical.choice','Quot.sound'}, axioms
assert set(declared)==set(wanted), set(wanted)-set(declared)
print('Axioms',*sorted(axioms),sep='\t')
print('Theorem','Name ID','Type expression ID','Proof expression ID',sep='\t')
for n in wanted:
    print(n,*declared[n],sep='\t')
