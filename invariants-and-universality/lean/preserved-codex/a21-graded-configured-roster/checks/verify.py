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
assert len(imports)==len(set(imports))==4534
assert len(modules)==len(set(modules))==12
assert manifest('source.sha256')==['src/'+m+'.lean' for m in modules]
assert manifest('objects.sha256')==['verified/'+m+'.olean' for m in modules]
manifest('frozen.sha256')
assert set(P('src').iterdir())=={P('src',m+'.lean') for m in modules}
names=[]
seen={'NTNNestedFamily'}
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
print('PASS 12 strict trust-zero compilations and 12 separate per-module replays')
named=P('receipts/named-kernel.log').read_text()
ax=P('receipts/axioms.log').read_text()
assert len(names)==len(set(names))==79
for s,driver in [(named,'NamedReplay'),(ax,'Axioms')]:
 for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','checks/'+driver+'.lean']:
  assert sha(n)+'  '+n in s,n
 assert 'warning:' not in s and 'error:' not in s and 'lean --trust=0 -j2 -DwarningAsError=true' in s
assert 'stock roots #[Init, NTNNestedFamily]' in named
assert 'replaying 208 distinct declarations, no added axioms or sorryAx uses' in named
assert named.endswith('PASS named kernel replay exit 0\n')
assert re.findall('^input (\\S+),',named,re.M)==modules
assert re.findall(r'^PASS Lean.Kernel.Environment.replay (\S+) type and proof match$',named,re.M)==names
assert ax.endswith('PASS axiom reports exit 0\n')
reports=re.findall(r"^'(\S+)' (?:depends on axioms: \[(.+?)\]|does not depend on any axioms)$",ax,re.M)
assert [n for n,z in reports]==names
assert all(not z or set(z.split(', '))<=set(['propext','Classical.choice','Quot.sound']) for _,z in reports)
assert 'sorryAx' not in ax
print('PASS 208 fresh declarations and all 79 named type/proof comparisons against replay from the authenticated imports')
print('PASS 79 original source-bound axiom reports within propext, Classical.choice, Quot.sound')

for n in ['Roster.classify_onto','Roster.truncate_comp','Roster.fiber_card','Roster.adjacent_card','scale_adjacent','first_read','next_read','book_first','book_next','path_odometer','path_sibling','chosen_fibers','path_birth_q','configured_rosters']:
 full='ToralAbC.Nested.Graded.'+n
 print('PASS',full,dict(reports)[full])
assert not P('receipts/providers.log').read_bytes()
assert P('receipts/frozen.log').read_bytes()==P('receipts/frozen-final.log').read_bytes()
assert 'PASS original object hashes 13470 parts, all 48 retained project providers and stock' in P('receipts/frozen.log').read_text() and P('receipts/frozen.log').read_text().splitlines()[-1]=='PASS NTNQuotients 5e0661cba422756615af26d7f72f5801c5eeeb73'
def table(p):
 return [line.split('\t') for line in P(p).read_text().splitlines()[1:]]
assert imports==[r[1] for r in table('providers.tsv')]
assert [r[1] for r in table('lengths.tsv')]==modules
assert [m for m in imports if m in modules]==imports[-12:]
mapped=table('public-providers.tsv')
assert len(mapped)==len({r[1] for r in mapped})==48
assert {r[1] for r in mapped}=={r[1] for r in table('providers.tsv') if r[2] in {'smooth','finite','nested'}}
for r in mapped:assert imports[int(r[0])-1]==r[1]
print('PASS full import order and all 48 application donor identities')

typed=P('receipts/types.log').read_text()
assert typed.endswith('PASS checked types exit 0\n') and 'error:' not in typed and 'warning:' not in typed
for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','modules-order','checks/Types.lean']:
 assert sha(n)+'  '+n in typed,n
short=' '.join(typed.split())
for expr in [
 'Nat.card (R.Fiber h k q) = b ^ (u - t)',
 'Nat.card (R.Fiber ⋯ k q) = b',
 'Nat.card { x // R.project h x = q } = b ^ (d - t)',
 'Nat.card ((numerical n r).Fiber ⋯ k q) = 2 ^ (4 * Scale.E n)',
 '(firstRoster P).code.symm x = P.firstRow ((twoDigits P).symm x)',
 '(W₀ P B e).letters w ((colMap ⋯) (firstSlot P j), (stageZero P B e).code.symm x) = P.origin ((twoDigits P).symm x) j',
 '(W₁ P B e).letters (cut (bits (History.control T)) 2) ((colMap ⋯) i, (stageOne P B e).code.symm x)',
 'pathWord P B e T ((stageOne P B e).code.symm x) i j = (P.S (phaseOne P B e).a).odometer',
 'Nat.card ((stageZero Plan.chosen B e).Fiber ⋯ k q) = 2 ^ (4 * Scale.E 1)',
 'Nat.card ((stageOne Plan.chosen B e).Fiber ⋯ k q) = 2 ^ (4 * Scale.E 2)',
 'pathCentral P B e T x y ↔ (P.S (phaseOne P B e).a).q',
 'Nat.card { y // pathProduct P B e T y x } = P.B ^ 2',
 '(History.second T).length = 2 → ∀ (x : RowOf (W₁ P B e)), Nat.card { y // pathCentral P B e T y x } = P.B',
 'configured_rosters : ∀ (P : Plan) (B : Book Bits) (e : Tolerances), (stageZero P B e).Counts ∧ (stageOne P B e).Counts',
 'History.birthBit T = false ∧ (Function.Injective fun k => pathWord P B e T (row k)) ∧ ∀ (k l : Fin P.B), pathProduct P B e T (row k) (row l)']:
 assert expr in short,expr
defs=re.findall('^#print (.+)$',P('checks/Types.lean').read_text(),re.M)
assert len(defs)==73
for d in defs:assert 'def '+d in typed or 'structure '+d in typed,d
assert set(names)<=set(re.findall('^#check @(.+)$',P('checks/Types.lean').read_text(),re.M))
print('PASS actual prefix quotient, suffix, both book reads, chosen scale, birth and sibling distinctions, declarations printed',len(defs))
for path in ('providers.tsv','provider-objects.tsv','modules-order'):
 assert P(path).read_bytes().startswith(P('../Nested',path).read_bytes())
print('PASS literal endpoint types and byte-identical prefix for every carried source and object identity')
