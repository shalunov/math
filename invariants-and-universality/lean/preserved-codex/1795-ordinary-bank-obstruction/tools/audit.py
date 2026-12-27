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
audit="""import OrdinaryBankObstruction1795

#check @IU1795.Ordinary.Canonical.canonical_fold_17_9_5
#check @IU1795.Ordinary.Weight.injection_iff
#print IU1795.Ordinary.Weight.InternalChoice
#print IU1795.Ordinary.Hosts.Miss
#check @IU1795.Ordinary.Images.one_arity_images_17_9_5
#print IU1795.Ordinary.Images.MetricGuest
#print IU1795.Ordinary.Images.TopEmbedding
#check @IU179.Packing.marked_length
#check @IU179.Packing.unmarked_length
#check @IU179.realClarkson
#check @IU179.smallRow
"""
audit+=''.join(('#check @' if k=='theorem' else '#print ')+n+'\n' for _,_,k,n in rows)
P('checks/BankAudit1795.lean').write_text(audit+''.join('#print axioms '+n+'\n' for n in names))
print(len(rows))
