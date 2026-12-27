from pathlib import Path as P
import re
rows=[]
for m in P('order').read_text().splitlines():
 p=P('src',m+'.lean')
 ns=''
 for i,l in enumerate(p.read_text().splitlines(),1):
  if l.startswith('namespace '):ns+=l.split()[1]+'.'
  if l.startswith('end '):ns=ns[:-len(l.split()[1])-1]
  z=re.match(r'^(theorem|def|abbrev|structure|inductive) (\S+)',l)
  if z: rows.append([str(p),str(i),z[1],ns+z[2]])
P('manifests/delta.tsv').write_text('source\tline\tkind\tname\n'+''.join('\t'.join(r)+'\n' for r in rows))
base='IU1795.Ordinary.'
names=[r[-1] for r in rows]
assert len(names)==len(set(names))
audit="""import RealCompletion1795

#check @IU1795.Ordinary.Norm.real_support_omission_17_9_5

#check @IU1795.Ordinary.Total.internal_norm_17_9_5

#check @IU1795.Ordinary.Linear.real_finite_spaces_17_9_5

#check @IU1795.Ordinary.Scalar.ordinary_scalar_line_17_9_5

#check @IU1795.Ordinary.Parts.difference_peak_17_9_5

#check @IU1795.Ordinary.Size.ordinary_prime_guests_17_9_5

#check @IU1795.Ordinary.Cauchy.ordinary_complete_prime_17_9_5

#check @IU1795.Ordinary.Fourth.ordinary_prime_supports_17_9_5

#check @IU1795.Ordinary.Transport.ordinary_bank_obstruction_17_9_5
#print IU1795.Ordinary.Transport.CodeSpace
#print IU1795.Ordinary.Transport.EmbeddingTest
#check @IU1795.Ordinary.Transport.literalRowSum
#check @IU1795.Ordinary.Transport.rowLength_eq
#print IU1795.Ordinary.Normalize.Compatible
#print IU1795.Ordinary.Images.MetricGuest
"""
audit+=''.join(('#check @' if k=='theorem' else '#print ')+n+'\n' for _,_,k,n in rows)
P('checks/BanachAudit1795.lean').write_text(audit+''.join('#print axioms '+n+'\n' for n in names))
print(len(rows))
