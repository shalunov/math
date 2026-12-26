"""Regenerate the §8.4.4 proof inventory from src and the pinned, public §8.4.2 checkout."""
from pathlib import Path
import re,sys,hashlib
src=Path('src')
terminal='IU844PosPart'
pub=Path(sys.argv[1])
published=(pub/'checks/order.tsv').read_text()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert hashlib.sha256(published.encode()).hexdigest()=='0a5bfef1c3f5f6648d2c082bd46034da3b70977ae6e71a9e0e5427191e67c7c1'
assert sha(pub/'checks/Kernel.lean')=='0f964ecc8a04e733e668d7704f020ce93cefc8e8f7f8d71dba77dfb0c4032f8c'
donors={}
for row in published.splitlines():
 i,d,js=row.split('\t')
 assert all(j in donors or j=='Mathlib.ModelTheory.Semantics' for j in js.split())
 assert sha(pub/(i+'.lean'))==d
 donors[i]=js.split()
seen=set();order=[];need=set()
def visit(i):
 if i in seen or i in need or i=='Mathlib.ModelTheory.Definability':return
 if i in donors:
  need.add(i)
  for j in donors[i]:
   if j!='Mathlib.ModelTheory.Semantics':visit(j)
  return
 seen.add(i)
 p=src/(i+'.lean')
 txt=p.read_text()
 if re.search(r'\b(?:sorry|admit|axiom|implemented_by|unsafe|native_decide|extern)\b',txt):raise ValueError(i)
 imps=re.findall(r'^import (\S+)',txt,re.M)
 for imp in imps:visit(imp)
 order.append((i,imps))
visit(terminal)
assert need==set(donors)
assert set(p.stem for p in src.glob('IU*.lean'))==seen
split=next(k for k,(i,_) in enumerate(order) if i=='IU844Link')
fmt=lambda rows:''.join(i+'\t'+sha(src/(i+'.lean'))+'\t'+' '.join(js)+'\n' for i,js in rows)
Path('consumer.tsv').write_text(fmt(order[:split]))
Path('bridge.tsv').write_text(fmt(order[split:]))
Path('imports.tsv').write_text(published+fmt(order))
audit=['import '+terminal,'set_option pp.universes true','set_option pp.fullNames true','set_option pp.proofs false','set_option maxRecDepth 6200','universe u','#check (IU844.printed_internal_positive_part_8_4_4.{u} : IU844.Statement.{u})','#print IU844.printed_internal_positive_part_8_4_4','#print IU842.Printed','#check IU842.printed_internal_raw_comparisons_8_4_2.{u}','#print axioms IU842.printed_internal_raw_comparisons_8_4_2']
decs=[]
for i,_ in order:
 txt=(src/(i+'.lean')).read_text()
 ns=[]
 for line in txt.splitlines():
  if line.startswith('namespace '):ns.append(line.split()[1])
  if line.startswith('end '):assert ns.pop()==line.split()[1]
  m=re.match('^(?:noncomputable )?(structure|theorem|def|instance) ([^ ]+)',line)
  if m:
   kind,name=m.groups()
   if kind=='instance' and name==':':name='inst'+line.split(' : ')[1].split()[0]
   name='.'.join(ns+[name])
   audit.append(('#check ' if kind in ['theorem','instance'] else '#print ')+name)
   audit.append('#print axioms '+name)
   decs.append((i,kind,name))
assert len({n for _,_,n in decs})==len(decs)
Path('declarations.tsv').write_text(''.join('\t'.join(row)+'\n' for row in decs))
Path('Audit844.lean').write_text('\n'.join(audit)+'\n')
files=['manifest.py','compile.sh','replay.sh','verify.py','check.sh']+['src/'+i+'.lean' for i,_ in order]+['Audit844.lean','imports.tsv','consumer.tsv','bridge.tsv','declarations.tsv']
Path('SOURCES.sha256').write_text(''.join(sha(Path(p))+'  '+p+'\n' for p in files))
print(len(order),'new modules,',len(donors),'published,',len(decs),'named source declarations')
