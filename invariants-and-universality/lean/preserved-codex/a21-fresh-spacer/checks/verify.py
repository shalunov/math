from pathlib import Path as P
import os,re,hashlib
os.chdir(P(__file__).resolve().parent.parent)
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def manifest(name):
 rows=[l.split('  ',1) for l in P(name).read_text().splitlines()]
 assert len(set(n for _,n in rows))==len(rows)
 for h,n in rows:assert sha(n)==h,n
 return [n for h,n in rows]
modules=P('checks/order').read_text().splitlines()
imports=P('modules-order').read_text().splitlines()
assert len(imports)==len(set(imports))==4510
assert len(modules)==len(set(modules))==7
assert manifest('source.sha256')==['src/'+m+'.lean' for m in modules]
assert manifest('objects.sha256')==['verified/'+m+'.olean' for m in modules]
manifest('frozen.sha256')
assert set(P('src').iterdir())=={P('src',m+'.lean') for m in modules}
names=[]
seen={'IUDecoration','IUInduction'}
for m in modules:
 f=P('src',m+'.lean');o=P('verified',m+'.olean');raw=f.read_text()
 assert raw.endswith('\n') and not re.search(r'\b(axiom|sorry|sorryAx|admit|unsafe|extern|partial|opaque|implemented_by|native_decide)\b|^#|set_option',raw,re.M)
 deps=re.findall('^import (\\S+)',raw,re.M)
 assert deps and all(d in seen and imports.index(d)<imports.index(m) for d in deps)
 seen.add(m)
 ns=[]
 for l in raw.splitlines():
  if l.startswith('namespace '):ns.append(l.split()[1])
  if l.startswith('end '):assert ns.pop()==l.split()[1]
  if l.startswith('theorem '):names.append('.'.join(ns+[l.split()[1]]))
 assert not ns
 c=P('receipts/compiler-'+m+'.log').read_text()
 k=P('receipts/kernel-'+m+'.log').read_text()
 assert c.endswith('PASS compiler exit 0 '+m+'\n') and 'Lean (version 4.35.0' in c
 assert 'lean --trust=0 -j2 -DwarningAsError=true -o ../verified/'+o.name+' '+f.name in c
 assert k.endswith('PASS kernel replay from imports exit 0 '+m+'\n')
 assert 'replaying '+m+'\n' in k
 assert sha(f)+'  '+f.name in c and sha(f)+'  '+f.name in k and sha(o)+'  ../'+str(o) in k
 assert 'warning:' not in c+k and 'error:' not in c+k
print('PASS seven strict trust-zero compilations and seven separate per-module replays')
named=P('receipts/named-kernel.log').read_text()
ax=P('receipts/axioms.log').read_text()
assert len(names)==len(set(names))==54
for s,driver in [(named,'NamedReplay'),(ax,'Axioms')]:
 for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','checks/'+driver+'.lean']:
  assert sha(n)+'  '+n in s,n
 assert 'warning:' not in s and 'error:' not in s and 'lean --trust=0 -j2 -DwarningAsError=true' in s
assert 'stock roots #[Init, IUDecoration, IUInduction]' in named
assert 'replaying 179 distinct declarations, no added axioms or sorryAx uses' in named
assert named.endswith('PASS named kernel replay exit 0\n')
assert re.findall('^input (\\S+),',named,re.M)==modules
assert re.findall(r'^PASS Lean.Kernel.Environment.replay (\S+) type and proof match$',named,re.M)==names
assert ax.endswith('PASS axiom reports exit 0\n')
reports=re.findall(r"^'(\S+)' (?:depends on axioms: \[(.+?)\]|does not depend on any axioms)$",ax,re.M)
assert [n for n,z in reports]==names
assert all(not z or set(z.split(', '))<=set(['propext','Classical.choice','Quot.sound']) for _,z in reports)
assert 'sorryAx' not in ax
print('PASS 179 fresh declarations and all 54 named type/proof comparisons against replay from the authenticated imports')
print('PASS 54 original source-bound axiom reports within propext, Classical.choice, Quot.sound')
for n in ['restrict_pairs','deletion_bound','physical_positions','block_restriction','long_block_loss','Frames.hits_bound','twist_loss','name_loss','name_loss_real']:
 full='ToralAbC.Symbolic.Spacer.'+n
 print('PASS',full,dict(reports)[full])
