from pathlib import Path
import re
n='IUActualRelativeOrdinalMultiplication'
src=Path(f'src/{n}.lean').read_text()
names=[]
ns=[]
for line in src.splitlines():
 if line.startswith('namespace '): ns.append(line.split()[1])
 if line.startswith('end '): assert ns.pop()==line.split()[1]
 m=re.match(r'^(?:theorem|def|abbrev|lemma) ([\w.]+)',line)
 if m:names.append('.'.join(ns+[m[1]]))
assert len(names)==len(set(names)) and not ns and len(names)>40
endpoints=['DP.productNext','World.mul_lt','World.productNext_iff','World.mulStep_iff','World.mulHistory_iff',
 'World.mulHistoryFormula_iff','World.mulHistoryFormula_toZFSet','World.mulHistoryFormula_empty',
 'World.mulHistoryFormula_first','World.mulHistoryFormula_succ','World.mulHistoryFormula_limit',
 'World.mulRows_mem','World.unique_mulHistory','World.bounded_mulHistory','World.mulFormula_iff',
 'World.mulFormula_toZFSet','World.unique_mul']
lines=[f'import {n}','set_option pp.universes true']
for name in names:lines += ['#check @'+name,'#print axioms '+name]
for ep in endpoints:
 name,=[x for x in names if x.endswith('.'+ep)]
 lines.append('#print '+name)
with open('evidence/audit.lean','x') as f:f.write('\n'.join(lines)+'\n')
print(len(names),'named declarations and',len(endpoints),'expanded endpoints')
