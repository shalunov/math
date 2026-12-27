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
assert len(imports)==len(set(imports))==4575
assert len(modules)==len(set(modules))==1
assert manifest('source.sha256')==['src/'+m+'.lean' for m in modules]
assert manifest('objects.sha256')==['verified/'+m+'.olean' for m in modules]
manifest('frozen.sha256')
assert set(P('src').iterdir())=={P('src',m+'.lean') for m in modules}
names=[]
seen={'PTProjected'}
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
print('PASS strict trust-zero compilation and separate module replay')
named=P('receipts/named-kernel.log').read_text()
ax=P('receipts/axioms.log').read_text()
assert len(names)==len(set(names))==5
for s,driver in [(named,'NamedReplay'),(ax,'Axioms')]:
 for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','checks/'+driver+'.lean']:
  assert sha(n)+'  '+n in s,n
 assert 'warning:' not in s and 'error:' not in s and 'lean --trust=0 -j2 -DwarningAsError=true' in s
assert 'stock roots #[Init, PTProjected]' in named
assert 'replaying 9 distinct declarations, no added axioms or sorryAx uses' in named
assert named.endswith('PASS named kernel replay exit 0\n')
assert re.findall('^input (\\S+),',named,re.M)==modules
assert re.findall(r'^PASS Lean.Kernel.Environment.replay (\S+) type and proof match$',named,re.M)==names
assert ax.endswith('PASS axiom reports exit 0\n')
reports=re.findall(r"^'(\S+)' (?:depends on axioms: \[(.+?)\]|does not depend on any axioms)$",ax,re.M)
assert [n for n,z in reports]==names
assert all(not z or set(z.split(', '))<=set(['propext','Classical.choice','Quot.sound']) for _,z in reports)
assert 'sorryAx' not in ax
print('PASS 9 fresh declarations and all 5 named type/proof comparisons against replay from the authenticated imports')
print('PASS 5 original source-bound axiom reports within propext, Classical.choice, Quot.sound')

for n in ['width_min','physical_crop_min','occupied_crop','physical_loss','apart_of_depth_two_pair_ne']:
 full='ToralAbC.Symbolic.DepthTwo.'+n
 print('PASS',full,dict(reports)[full])
assert not P('receipts/providers.log').read_bytes()
assert P('receipts/frozen.log').read_bytes()==P('receipts/frozen-final.log').read_bytes()
assert P('receipts/frozen.log').read_text().endswith('PASS\n')
def table(p):
 return [line.split('\t') for line in P(p).read_text().splitlines()[1:]]
assert imports==[r[1] for r in table('providers.tsv')]
assert [r[1] for r in table('lengths.tsv')]==modules
assert [m for m in imports if m in modules]==imports[-1:]
mapped=table('public-providers.tsv')+table('carry-providers.tsv')
assert len(mapped)==len({r[1] for r in mapped})==100
assert {r[1] for r in mapped}=={r[1] for r in table('providers.tsv') if r[2] in {'smooth','finite','spacer','replacement','nested','anchor','fine','identity','projected'}}
for r in mapped:assert imports[int(r[0])-1]==r[1]
print('PASS full import order and all 100 application donor identities')

typed=P('receipts/types.log').read_text()
assert typed.endswith('PASS checked types exit 0\n') and 'error:' not in typed and 'warning:' not in typed
for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','modules-order','checks/Types.lean']:
 assert sha(n)+'  '+n in typed,n
short=' '.join(typed.split())
assert '∀ (e : Tolerances) (w v : Word Bits 2) (j k : Rule.Row e 2) {o T p U : ℕ}, (w, j) ≠ (v, k) → o + T ≤ (Rule.name e true 2 w j).length → p + U ≤ (Rule.name e true 2 v k).length → (Rule.angle e 2).q ≤ T * 16 → (Rule.angle e 2).q ≤ U * 16 → 0 < (Replacement.projected e 1 (fun h i => (h, i)) w j o T).length ∧ 0 < (Replacement.projected e 1 (fun h i => (h, i)) v k p U).length ∧ 2 / 3 ≤ Spacer.fbar (Replacement.projected e 1 (fun h i => (h, i)) w j o T) (Replacement.projected e 1 (fun h i => (h, i)) v k p U)' in short
assert 'apart_of_depth_two_pair_ne : ∀ (e : Tolerances) (w v : Word Bits 2) (j k : Rule.Row e 2), (w, j) ≠ (v, k) → Replacement.Apart (Rule.angle e 2).q 16 (1 / 64) (Rule.name e true 2 w j) (Rule.name e true 2 v k)' in short
assert '∀ (o a p b : ℕ), o + a ≤ u.length → p + b ≤ v.length → L ≤ a * R → L ≤ b * R → α ≤ Spacer.fbar (Spacer.crop u o a) (Spacer.crop v p b)' in short
assert 'Replacement.OldApart e 1 g w v j k 16 (1 / 8)' in short
assert '2 / ↑(Rule.ell e 1) + 16 * ↑(Rule.angle e 1).q / ↑(T + U) < 1 / 192' in short
assert 'Spacer.allowance (Rule.angle e 1).q (Rule.ell e 1) T + 2 * (Rule.angle e 1).q ≤ T' in short
assert all(t in raw for t in ['projected_separation e w v j k hn','DepthOne.oldApart_any_label e (fun h i => (h,i)) w v j k','Replacement.name_replacement e 1 (fun h i => (h,i)) w v j k'])
defs=re.findall('^#print (.+)$',P('checks/Types.lean').read_text(),re.M)
assert len(defs)==10
for d in defs:assert 'def '+d in typed,d
assert set(names)<=set(re.findall('^#check @(.+)$',P('checks/Types.lean').read_text(),re.M))
print('PASS actual independent crop guards, pair labels, loss and physical endpoint, definitions',len(defs))
for path in ('providers.tsv','provider-objects.tsv','modules-order'):
 assert P(path).read_bytes().startswith(P('../Projected',path).read_bytes())
print('PASS literal endpoint types and byte-identical prefix for every carried source and object identity')
