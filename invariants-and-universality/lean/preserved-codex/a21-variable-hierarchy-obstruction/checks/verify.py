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
assert len(imports)==len(set(imports))==4587
assert len(modules)==len(set(modules))==28
assert manifest('source.sha256')==['src/'+m+'.lean' for m in modules]
assert manifest('objects.sha256')==['verified/'+m+'.olean' for m in modules]
manifest('frozen.sha256')
assert set(P('src').iterdir())=={P('src',m+'.lean') for m in modules}
names=[]
seen={'SWScheduled','IUDecoration','FSTwist'}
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
print('PASS 28 strict trust-zero compilations and 28 separate per-module replays')
named=P('receipts/named-kernel.log').read_text()
ax=P('receipts/axioms.log').read_text()
assert len(names)==len(set(names))==153
for s,driver in [(named,'NamedReplay'),(ax,'Axioms')]:
 for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','checks/'+driver+'.lean']:
  assert sha(n)+'  '+n in s,n
 assert 'warning:' not in s and 'error:' not in s and 'lean --trust=0 -j2 -DwarningAsError=true' in s
assert 'stock roots #[Init, SWScheduled, IUDecoration, FSTwist]' in named
assert 'replaying 415 distinct declarations, no added axioms or sorryAx uses' in named
assert named.endswith('PASS named kernel replay exit 0\n')
assert re.findall('^input (\\S+),',named,re.M)==modules
assert re.findall(r'^PASS Lean.Kernel.Environment.replay (\S+) type and proof match$',named,re.M)==names
assert ax.endswith('PASS axiom reports exit 0\n')
reports=re.findall(r"^'(\S+)' (?:depends on axioms: \[(.+?)\]|does not depend on any axioms)$",ax,re.M)
assert [n for n,z in reports]==names
assert all(not z or set(z.split(', '))<=set(['propext','Classical.choice','Quot.sound']) for _,z in reports)
assert 'sorryAx' not in ax
print('PASS 415 fresh declarations and all 153 named type/proof comparisons against replay from the authenticated imports')
print('PASS 153 original source-bound axiom reports within propext, Classical.choice, Quot.sound')

for n in ['height_eq','realized','local_stage','smooth_realization','native_pairs','instruction_read','adjacent','free','predecessor','skew_old','reblocking','propagated','birth_test','birth_product','name_inj','word_count','no_uniform_separation','even_column_iff','small_outside_orbit','crop_loss','group_bound','odd_actions_iff','uniform_physical','uniform_language','variable_hierarchy']:
 full='ToralAbC.Nested.Variable.'+n
 print('PASS',full,dict(reports)[full])
assert not P('receipts/providers.log').read_bytes()
assert P('receipts/frozen.log').read_bytes()==P('receipts/frozen-final.log').read_bytes()
assert 'PASS original object hashes 13495 parts, all 73 retained project providers and stock' in P('receipts/frozen.log').read_text()
def table(p):
 return [line.split('\t') for line in P(p).read_text().splitlines()[1:]]
assert imports==[r[1] for r in table('providers.tsv')]
assert [r[1] for r in table('lengths.tsv')]==modules
assert [m for m in imports if m in modules]==modules
mapped=table('carried-providers.tsv')
assert len(mapped)==len({r[1] for r in mapped})==85
assert {r[1] for r in mapped}=={r[1] for r in table('providers.tsv') if r[2] in {'smooth','finite','nested','graded','scheduled','spacer'}}
for r in mapped:
 assert imports[int(r[0])-1]==r[1]
 assert r[10]=='shalunov/math' and len(r[11])==40
 assert sha(r[3])==r[6] and sha(r[7])==r[9]
print('PASS full import order and all 85 project donor identities')
typed=P('receipts/types.log').read_text()
assert typed.endswith('PASS checked types exit 0\n') and 'error:' not in typed and 'warning:' not in typed
for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','modules-order','checks/Types.lean']:
 assert sha(n)+'  '+n in typed,n
short=' '.join(typed.split())
for expr in [
 'height T e n = Scale.rows n (rank T n)',
 'actual T e n = (frame T e n).entry (phase T e n).past',
 '(fromOld T e n) (rowLabel ((D.instruction.perm w) ((nativeCol T e n) z, (nativeRow T e n) j))) = old T e n j z',
 'W.letters w (finProdFinEquiv ((finRotate',
 'Fintype.card { z // old T e n j z = x } = 2 ^ exponent T n * (angle T e n).q * Scale.p (n + 1) ^ 2',
 'Function.LeftInverse f.rev f.up ∧ Function.LeftInverse f.up f.rev',
 'MeasureTheory.MeasurePreserving (⇑(limit e T).torus.symm) area area',
 '(List.map (name T e false m) (occurrences T e m i j)).flatten = name T e false (m + i) j',
 'Window.central (Scale.p (n + 1)) (frame T e n).grid.J',
 'π T ⋯ j = π T ⋯ k ↔ trace T e h i j = trace T e h i k',
 'Nat.card { y // lower T ⋯ h y = q } = 2 ^ (4 * Scale.E n)',
 'present T n t g → ∀ (q : Q T h), (move T h g) q = q → g = 0',
 'π T ht (old T e n k z) = (move T ht g) (π T ht (old T e n j ((toggle (Symbolic.Branch.parity g)) z)))',
 'π T ⋯ (old T e n k z) = π T ⋯ (old T e n j z) ↔ Symbolic.Branch.rho d g = 0',
 'Finite { g // present T n t g } ∧ Nat.card { g // present T n t g } < 2 ^ Scale.E n',
 'OddActions T e ↔ Symbolic.Branch.HasBranch T',
 'Symbolic.Spacer.penalty (angle T e n).q (ell T e n) L K ≤',
 '∀ (g : Symbolic.Branch.Vector), (move T ⋯ g) (π T ⋯ j) ≠ π T ⋯ k',
 'Symbolic.Spacer.fbar (name T e true (n + 1) j) (name T e true (n + 1) k) ≤ 1 / ↑(n + 1)']:
 assert expr in short,expr
defs=re.findall('^#print (.+)$',P('checks/Types.lean').read_text(),re.M)
assert len(defs)==97
for d in defs:assert 'def '+d in typed or 'structure '+d in typed,d
assert names==re.findall('^#check @(.+)$',P('checks/Types.lean').read_text(),re.M)
print('PASS native reads, counts, smooth family, quotients, signs, finite action criterion, crop and outside-orbit obstruction, definitions printed',len(defs))
for path in ('providers.tsv','provider-objects.tsv','modules-order'):
 assert P(path).read_bytes().startswith(P('../Scheduled',path).read_bytes())
assert sha('../Scheduled/SHA256SUMS')=='182cf9fa7790114357d7a1a83d01d7ed4e217bf5ac27d0cb6c976380155faf3e'
assert sum(int(row[2]) for row in table('lengths.tsv'))==1999
assert sum(int(row[3]) for row in table('lengths.tsv'))==80256
assert sum(int(n) for n in re.findall('^input [A-Za-z]+, ([0-9]+) declarations',named,re.M))==415
assert len(table('provider-objects.tsv'))==13535
print('PASS retained Scheduled manifest, order, 1999 source lines, 80256 source bytes, 415 kernel declarations')
