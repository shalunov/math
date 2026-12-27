from pathlib import Path
import re
n='IUActualRelativeCutTemplate'
src=Path(f'src/{n}.lean').read_text()
names=[]
endpoints=[]
ns=[]
for line in src.splitlines():
 if line.startswith('namespace '): ns.append(line.split()[1])
 if line.startswith('end '): assert ns.pop()==line.split()[1]
 m=re.match(r'^(?:theorem|def|abbrev|lemma) ([\w.]+)',line)
 if m:names.append('.'.join(ns+[m[1]]))
 if line.startswith('theorem '):endpoints.append(names[-1])
assert len(names)==len(set(names)) and not ns and len(names)==189
assert len(endpoints)==112
lines=[f'import {n}','set_option pp.universes true']
for name in names:lines += ['#check @'+name,'#print axioms '+name]
for ep in names:
 name,=[x for x in names if x==ep]
 lines.append('#print '+name)
with open('evidence/audit.lean','x') as f:f.write('\n'.join(lines)+'\n')
print(len(names),'named declarations and',len(endpoints),'theorems. All names expanded.')
