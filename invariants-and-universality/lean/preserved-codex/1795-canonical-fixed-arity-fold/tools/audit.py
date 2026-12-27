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
audit="""import CanonicalFold1795

#print IU1795.Ordinary.Weight.WeightResult
#print IU1795.Ordinary.Images.AtArity
#print IU1795.Ordinary.Images.ImagesBySets
#print IU1795.Ordinary.Clock
#print IU1795.Ordinary.orderKeys
#print IU1795.Ordinary.Hosts.atSlot
#print IU1795.Ordinary.Hosts.word
#print IU1795.Ordinary.Hosts.read
#print IU1795.Ordinary.Hosts.output
#print IU1795.Ordinary.Hosts.Bank
#print IU1795.Ordinary.Hosts.Miss
#check @IU1795.Ordinary.Frame.prod
#check @IU1795.Ordinary.Frame.power
#check @IU1795.Ordinary.Relation.graph
#check @IU1795.Ordinary.Weight.compose
#check @IU1795.Ordinary.Images.one_arity_images_17_9_5
"""
audit+=''.join(('#check @' if k=='theorem' else '#print ')+n+'\n' for _,_,k,n in rows)
P('checks/TraceAudit1795.lean').write_text(audit+''.join('#print axioms '+n+'\n' for n in names))
print(len(rows))
