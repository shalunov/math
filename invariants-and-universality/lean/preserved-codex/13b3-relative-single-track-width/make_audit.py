from pathlib import Path
import re
n='IUActualRelativeTrackWidth'
src=Path(f'src/{n}.lean').read_text()
names=[]
ns=[]
for line in src.splitlines():
 if line.startswith('namespace '): ns.append(line.split()[1])
 if line.startswith('end '): assert ns.pop()==line.split()[1]
 m=re.match(r'^(?:theorem|def|abbrev|lemma) ([\w.]+)',line)
 if m:names.append('.'.join(ns+[m[1]]))
assert len(names)==len(set(names)) and not ns and len(names)==36
endpoints=[name for name in names if name.split('.')[-1] not in
  {'trackGreatest','trackMarkers','trackMarkersFormula','trackWidthFormula','singleTrackFormula'}]
endpoints.extend(['IU.CardinalFoundation.Relative.Internal.DP.trackGreatest',
  'IU.CardinalFoundation.Relative.Internal.DP.trackMarkers'])
lines=[f'import {n}','set_option pp.universes true']
for name in names:lines += ['#check @'+name,'#print axioms '+name]
for ep in endpoints:
 name,=[x for x in names if x==ep]
 lines.append('#print '+name)
with open('evidence/audit.lean','x') as f:f.write('\n'.join(lines)+'\n')
print(len(names),'named declarations and',len(endpoints),'expanded endpoints')
