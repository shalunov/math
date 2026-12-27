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
assert len(imports)==len(set(imports))==4549
assert len(modules)==len(set(modules))==11
assert manifest('source.sha256')==['src/'+m+'.lean' for m in modules]
assert manifest('objects.sha256')==['verified/'+m+'.olean' for m in modules]
manifest('frozen.sha256')
assert set(P('src').iterdir())=={P('src',m+'.lean') for m in modules}
names=[]
seen={'BRNames','NTNMatch'}
for m in modules:
 f=P('src',m+'.lean');o=P('verified',m+'.olean');raw=f.read_text()
 assert raw.endswith('\n') and not re.search(r'\b(axiom|sorry|sorryAx|admit|unsafe|extern|partial|opaque|implemented_by|native_decide)\b|^#|set_option',re.sub(r'/-.*?-/','',raw,flags=re.S),re.M)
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
print('PASS eleven strict trust-zero compilations and eleven separate per-module replays')
named=P('receipts/named-kernel.log').read_text()
ax=P('receipts/axioms.log').read_text()
assert len(names)==len(set(names))==52
for s,driver in [(named,'NamedReplay'),(ax,'Axioms')]:
 for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','checks/'+driver+'.lean']:
  assert sha(n)+'  '+n in s,n
 assert 'warning:' not in s and 'error:' not in s and 'lean --trust=0 -j2 -DwarningAsError=true' in s
assert 'stock roots #[Init, BRNames, NTNMatch]' in named
assert 'replaying 147 distinct declarations, no added axioms or sorryAx uses' in named
assert named.endswith('PASS named kernel replay exit 0\n')
assert re.findall('^input (\\S+),',named,re.M)==modules
assert re.findall(r'^PASS Lean.Kernel.Environment.replay (\S+) type and proof match$',named,re.M)==names
assert ax.endswith('PASS axiom reports exit 0\n')
reports=re.findall(r"^'(\S+)' (?:depends on axioms: \[(.+?)\]|does not depend on any axioms)$",ax,re.M)
assert [n for n,z in reports]==names
assert all(not z or set(z.split(', '))<=set(['propext','Classical.choice','Quot.sound']) for _,z in reports)
assert 'sorryAx' not in ax
print('PASS 147 fresh declarations and all 52 named type/proof comparisons against replay from the authenticated imports')
print('PASS 52 original source-bound axiom reports within propext, Classical.choice, Quot.sound')

for n in ['finite_rate','coarse_rate','pair_raw','colored_rate','literal','Track.combined','normalize','match_bound','crop_bound','realized_pair','apart']:
 full='ToralAbC.Symbolic.DepthOne.'+n
 print('PASS',full,dict(reports)[full])
assert not P('receipts/providers.log').read_bytes()
assert P('receipts/frozen.log').read_bytes()==P('receipts/frozen-final.log').read_bytes()
assert P('receipts/frozen.log').read_text().endswith('PASS\n')
def table(p):
 return [line.split('\t') for line in P(p).read_text().splitlines()[1:]]
assert imports==[r[1] for r in table('providers.tsv')]
assert [r[1] for r in table('lengths.tsv')]==modules
assert [m for m in imports if m in modules]==imports[-11:]
mapped=table('public-providers.tsv')+table('replacement-providers.tsv')
assert len(mapped)==len({r[1] for r in mapped})==64
assert {r[1] for r in mapped}=={r[1] for r in table('providers.tsv') if r[2] in {'smooth','finite','spacer','replacement','nested'}}
for r in mapped:assert imports[int(r[0])-1]==r[1]
print('PASS full import order and all 64 application donor identities')
