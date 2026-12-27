from pathlib import Path as P
import re
rows=[]
for m in P('order').read_text().splitlines():
 p=P('src',m+'.lean')
 ns=''
 for i,l in enumerate(p.read_text().splitlines(),1):
  if l.startswith('namespace '):ns+=l.split()[1]+'.'
  if l.startswith('end '):ns=ns[:-len(l.split()[1])-1]
  z=re.match(r'^(theorem|def|abbrev|structure) (\S+)',l)
  if z: rows.append([str(p),str(i),z[1],ns+z[2]])
P('manifests/delta.tsv').write_text('source\tline\tkind\tname\n'+''.join('\t'.join(r)+'\n' for r in rows))
base='IU1795.Ordinary.'
names=[r[-1] for r in rows]
assert len(names)==len(set(names))
audit="""import OrdinaryWeight1795

#print IU1795.Ordinary.Normalize.Row.Laws
#print IU1795.Ordinary.Normalize.Presentations
#print IU1795.Ordinary.Normalize.HostResult
#print IU1795.Ordinary.Normalize.HostsBySets
#check @IU1795.Ordinary.Normalize.ordinary_host_normalization_17_9_5
""" 
audit+=''.join(('#check @' if k=='theorem' else '#print ')+n+'\n' for _,_,k,n in rows)
P('checks/WeightAudit1795.lean').write_text(audit+''.join('#print axioms '+n+'\n' for n in names))
print(len(rows))
