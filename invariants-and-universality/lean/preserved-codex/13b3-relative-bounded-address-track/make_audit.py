from pathlib import Path
import re
n='IUActualRelativeAddressTrack'
src=Path(f'src/{n}.lean').read_text()
names=[]
ns=[]
for line in src.splitlines():
 if line.startswith('namespace '): ns.append(line.split()[1])
 if line.startswith('end '): assert ns.pop()==line.split()[1]
 m=re.match(r'^(?:theorem|def|abbrev|lemma) ([\w.]+)',line)
 if m:names.append('.'.join(ns+[m[1]]))
assert len(names)==len(set(names)) and not ns and len(names)==48
endpoints=['DF.arithmetic', 'DF.addressSum', 'DF.addressMul', 'edgeTable_ord', 'rootTable_ord', 'zero_addresses', 'World.edgeTable_mem', 'World.rootTable_mem', 'World.edgeAddresses_mem', 'World.rootAddresses_mem', 'World.addressDomain_mem', 'DF.edgeTable', 'DF.rootTable', 'World.addressGraphsFormula_iff', 'World.addressGraphs_exist', 'World.addressTrackFormula_iff', 'World.addressTrackFormula_zero', 'World.edge_cut_lt', 'World.root_cut_lt', 'World.edge_hit_at', 'World.root_hit_at', 'World.edge_hit_iff', 'World.root_hit_iff', 'World.ordRelation_mem', 'World.unique_root_hit', 'World.read_addressTrack', 'World.unique_addressTrack', 'World.bounded_addressTrack']
lines=[f'import {n}','set_option pp.universes true']
for name in names:lines += ['#check @'+name,'#print axioms '+name]
for ep in endpoints:
 name,=[x for x in names if x.endswith('.'+ep)]
 lines.append('#print '+name)
with open('evidence/audit.lean','x') as f:f.write('\n'.join(lines)+'\n')
print(len(names),'named declarations and',len(endpoints),'expanded endpoints')
