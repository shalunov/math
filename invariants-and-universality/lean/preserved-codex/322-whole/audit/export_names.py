"""Inventory the names actually serialized by stock leanexport."""
from pathlib import Path
import json
targets=set(Path('receipts/export-targets.txt').read_text().splitlines())
names={0:''}
declared=set()
axioms=[]
for line in open('closure.jsonl'):
    kind=line.split('"',2)[1]
    if kind=='in':
        r=json.loads(line)
        seg=r.get('num',r.get('str'))
        value=str(seg.get('i',seg.get('str')))
        names[r['in']]=(names[seg['pre']]+'.' if seg['pre'] else '')+value
    elif kind in {'def','thm','opaque','quot','axiom','inductive'}:
        row=json.loads(line)[kind]
        items=[row] if kind!='inductive' else row['types']+row['ctors']+row['recs']
        for d in items:
            n=names[d['name']]
            assert n not in declared and not d.get('isUnsafe') and d.get('safety','safe')=='safe',n
            declared.add(n)
            if kind=='axiom':axioms.append(n)
assert len(targets)==2 and targets<=declared,targets-declared
assert set(axioms)=={'propext','Classical.choice','Quot.sound'}
print('Unique explicit targets',len(targets),'in exported declarations',len(declared),'missing 0')
print('Exported axioms',sorted(axioms))
print('All constructors, recursors and mutual inductive names included in declaration count.')
