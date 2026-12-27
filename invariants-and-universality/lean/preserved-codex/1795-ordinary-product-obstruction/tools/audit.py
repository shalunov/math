from pathlib import Path as P
import csv,re
rows=[]
for m in P("order").read_text().splitlines():
 p=P('src',m+'.lean')
 ns=''
 for i,l in enumerate(p.read_text().splitlines(),1):
  if l.startswith('namespace '):ns+=l.split()[1]+'.'
  if l.startswith('end '):ns=ns[:-len(l.split()[1])-1]
  z=re.match(r'^(theorem|def|abbrev|structure) (\S+)',l)
  if z: rows.append([str(p),str(i),z[1],ns+z[2]])
P('manifests/delta.tsv').write_text('source\tline\tkind\tname\n'+''.join('\t'.join(r)+'\n' for r in rows))
base='IU1795.Ordinary.'
names=['IU1794.Extension.Internal.Ordinary.ordinary_sets_17_9_4','IU1794.Extension.Internal.Ordinary.Exact.lower']+[r[-1] for r in rows]
assert len(names)==len(set(names))
audit="""import OrdinaryProduct1795

#print IU1794.Extension.Internal.Ordinary.BySets
#print IU1794.Extension.Internal.Ordinary.Minimum
#print IU1794.Extension.Internal.Ordinary.Exact
#print IU1794.Extension.Internal.Ordinary.View.Row
""" + ''.join('#print '+base+n+'\n' for n in """Coding.label Hosts Hosts.Basis Hosts.Operations Hosts.testGraph Hosts.suitable Hosts.Target Hosts.word Hosts.read Hosts.Miss Hosts.pointData Hosts.disagreement Hosts.againstList ProductResult ByOrdinary ProductsBySets ordinary_product_obstruction_17_9_5""".split())+''.join('#check @'+base+n+'\n' for n in """closedOps separate Relation.graph Coding.recoverLabel Hosts.makeTests Hosts.quotientTest Hosts.makeBank Hosts.omitBank Hosts.Miss.disagree Hosts.Miss.streamDisagreement Hosts.pointStreams Hosts.Miss.productDisagreement productResult ordinary_receiver_17_9_5""".split())
P('checks/ProductAudit1795.lean').write_text(audit+''.join('#print axioms '+n+'\n' for n in names))
print(len(rows))
