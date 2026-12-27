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
assert len(imports)==len(set(imports))==4562
assert len(modules)==len(set(modules))==3
assert manifest('source.sha256')==['src/'+m+'.lean' for m in modules]
assert manifest('objects.sha256')==['verified/'+m+'.olean' for m in modules]
manifest('frozen.sha256')
assert set(P('src').iterdir())=={P('src',m+'.lean') for m in modules}
names=[]
seen={'FAAnchor'}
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
print('PASS three strict trust-zero compilations and three separate per-module replays')
named=P('receipts/named-kernel.log').read_text()
ax=P('receipts/axioms.log').read_text()
assert len(names)==len(set(names))==15
for s,driver in [(named,'NamedReplay'),(ax,'Axioms')]:
 for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','checks/'+driver+'.lean']:
  assert sha(n)+'  '+n in s,n
 assert 'warning:' not in s and 'error:' not in s and 'lean --trust=0 -j2 -DwarningAsError=true' in s
assert 'stock roots #[Init, FAAnchor]' in named
assert 'replaying 15 distinct declarations, no added axioms or sorryAx uses' in named
assert named.endswith('PASS named kernel replay exit 0\n')
assert re.findall('^input (\\S+),',named,re.M)==modules
assert re.findall(r'^PASS Lean.Kernel.Environment.replay (\S+) type and proof match$',named,re.M)==names
assert ax.endswith('PASS axiom reports exit 0\n')
reports=re.findall(r"^'(\S+)' (?:depends on axioms: \[(.+?)\]|does not depend on any axioms)$",ax,re.M)
assert [n for n,z in reports]==names
assert all(not z or set(z.split(', '))<=set(['propext','Classical.choice','Quot.sound']) for _,z in reports)
assert 'sorryAx' not in ax
print('PASS 15 fresh declarations and all 15 named type/proof comparisons against replay from the authenticated imports')
print('PASS 15 original source-bound axiom reports within propext, Classical.choice, Quot.sound')

for n in ['list_decode_zero','node_zero','seen_empty','vector_zero','translation_zero','observed_bot','origin_eq_iff','shift_signs','decoded_injective','seed_eq_iff','apart_of_pair_ne','oldApart_any_label']:
 full='ToralAbC.Symbolic.DepthOne.'+n
 print('PASS',full,dict(reports)[full])
assert not P('receipts/providers.log').read_bytes()
assert P('receipts/frozen.log').read_bytes()==P('receipts/frozen-final.log').read_bytes()
assert P('receipts/frozen.log').read_text().endswith('PASS\n')
def table(p):
 return [line.split('\t') for line in P(p).read_text().splitlines()[1:]]
assert imports==[r[1] for r in table('providers.tsv')]
assert [r[1] for r in table('lengths.tsv')]==modules
assert [m for m in imports if m in modules]==imports[-3:]
mapped=table('public-providers.tsv')+table('carry-providers.tsv')
assert len(mapped)==len({r[1] for r in mapped})==85
assert {r[1] for r in mapped}=={r[1] for r in table('providers.tsv') if r[2] in {'smooth','finite','spacer','replacement','nested','anchor','fine'}}
for r in mapped:assert imports[int(r[0])-1]==r[1]
print('PASS full import order and all 85 application donor identities')

typed=P('receipts/types.log').read_text()
assert typed.endswith('PASS checked types exit 0\n') and 'error:' not in typed and 'warning:' not in typed
for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','modules-order','checks/Types.lean']:
 assert sha(n)+'  '+n in typed,n
assert 'seed e w j = seed e v k ↔ w = v ∧ j = k' in typed
assert '(w, j) ≠ (v, k) → Replacement.Apart (Rule.angle e 1).q 16 (1 / 2) (Rule.name e true 1 w j) (Rule.name e true 1 v k)' in typed
assert '∀ {A : Type} (e : Tolerances) (g : Word Bits 1 → Rule.Row e 1 → A)' in typed
assert 'Replacement.OldApart e 1 g w v j k 16 (1 / 8)' in typed
assert 'Saturation.observed w = ⊥' in typed
assert 'Saturation.origin w x = Saturation.origin w y ↔ x = y' in typed
assert 'Branch.shift w r g = 0 ∧ Branch.shift w r (-g) = 0 ∧ Branch.flip (Branch.shift w r g) = false' in typed
defs=['Encodable.decodeList','List.encodable','ToralAbC.node']+['ToralAbC.Symbolic.'+d for d in
 ['Branch.seen','Branch.Visible','Branch.Vector','Branch.subgroup','Branch.GroupAt','Branch.shift','Branch.flip','Saturation.observed','Saturation.origin','Saturation.code','Saturation.anchor','Rows.tag','DepthOne.linked','DepthOne.decoded','DepthOne.seed','Replacement.Apart','Replacement.OldApart']]
for d in defs:assert 'def '+d in typed,d
print('PASS actual decoder, subgroup, origin, seed, and metric definitions',len(defs))
for path in ('providers.tsv','provider-objects.tsv','modules-order'):
 assert P(path).read_bytes().startswith(P('../FineAnchor',path).read_bytes())
print('PASS literal endpoint types and byte-identical prefix for every carried source and object identity')
