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
assert len(imports)==len(set(imports))==4547
assert len(modules)==len(set(modules))==13
assert manifest('source.sha256')==['src/'+m+'.lean' for m in modules]
assert manifest('objects.sha256')==['verified/'+m+'.olean' for m in modules]
manifest('frozen.sha256')
assert set(P('src').iterdir())=={P('src',m+'.lean') for m in modules}
names=[]
seen={'GRRoster'}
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
print('PASS 13 strict trust-zero compilations and 13 separate per-module replays')
named=P('receipts/named-kernel.log').read_text()
ax=P('receipts/axioms.log').read_text()
assert len(names)==len(set(names))==81
for s,driver in [(named,'NamedReplay'),(ax,'Axioms')]:
 for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','checks/'+driver+'.lean']:
  assert sha(n)+'  '+n in s,n
 assert 'warning:' not in s and 'error:' not in s and 'lean --trust=0 -j2 -DwarningAsError=true' in s
assert 'stock roots #[Init, GRRoster]' in named
assert 'replaying 207 distinct declarations, no added axioms or sorryAx uses' in named
assert named.endswith('PASS named kernel replay exit 0\n')
assert re.findall('^input (\\S+),',named,re.M)==modules
assert re.findall(r'^PASS Lean.Kernel.Environment.replay (\S+) type and proof match$',named,re.M)==names
assert ax.endswith('PASS axiom reports exit 0\n')
reports=re.findall(r"^'(\S+)' (?:depends on axioms: \[(.+?)\]|does not depend on any axioms)$",ax,re.M)
assert [n for n,z in reports]==names
assert all(not z or set(z.split(', '))<=set(['propext','Classical.choice','Quot.sound']) for _,z in reports)
assert 'sorryAx' not in ax
print('PASS 207 fresh declarations and all 81 named type/proof comparisons against replay from the authenticated imports')
print('PASS 81 original source-bound axiom reports within propext, Classical.choice, Quot.sound')

for n in ['actual_rows','actual_old','actual_new','flat_index','cuts','central_at','slots_present','balanced','slot_count','receiver','instruction_list','inherited_product','stay_digit','edge_digit','center_digits','column_injective','inherited_fibers','center_fibers','birth_columns','aligned_words','scheduled_words']:
 full='ToralAbC.Nested.Scheduled.Stage.'+n
 print('PASS',full,dict(reports)[full])
assert not P('receipts/providers.log').read_bytes()
assert P('receipts/frozen.log').read_bytes()==P('receipts/frozen-final.log').read_bytes()
assert 'PASS original object hashes 13482 parts, all 60 retained project providers and stock' in P('receipts/frozen.log').read_text() and P('receipts/frozen.log').read_text().splitlines()[-1]=='PASS GRRoster 2ef12fe5c3304f5c4048d995874342570b89386f'
def table(p):
 return [line.split('\t') for line in P(p).read_text().splitlines()[1:]]
assert imports==[r[1] for r in table('providers.tsv')]
assert [r[1] for r in table('lengths.tsv')]==modules
assert [m for m in imports if m in modules]==imports[-13:]
mapped=table('carried-providers.tsv')
assert len(mapped)==len({r[1] for r in mapped})==60
assert {r[1] for r in mapped}=={r[1] for r in table('providers.tsv') if r[2] in {'smooth','finite','nested','graded'}}
for r in mapped:assert imports[int(r[0])-1]==r[1]
print('PASS full import order and all 60 application donor identities')

typed=P('receipts/types.log').read_text()
assert typed.endswith('PASS checked types exit 0\n') and 'error:' not in typed and 'warning:' not in typed
for n in ['source.sha256','objects.sha256','checks/order','frozen.sha256','modules-order','checks/Types.lean']:
 assert sha(n)+'  '+n in typed,n
short=' '.join(typed.split())
for expr in [
 'S.k = S.J * (S.N * S.unitSize)',
 'S.k / (2 * S.p * S.J) = S.p * S.unitSize',
 'Window.central S.p S.J S.k ↑(S.pack (g, v, z)) ↔ S.middle v',
 'S.pack (finProdFinEquiv (d, g), v, z) = finProdFinEquiv (d, S.localColumn (g, v, z))',
 'Fintype.card { z // S.read w j (S.place g v l z.1 z.2) = t } = ↑s',
 'Fintype.card { i // S.read w j i = t } = S.J * S.N * ↑S.L * ↑s',
 'S.old.code (S.read w j (S.place g v l x y)) i = S.old.code x i + S.digit (S.nextRows.code j (S.visible v i)) l',
 'S.projected w ⋯ j = S.projected w ⋯ k ↔ takeDigits ⋯ (S.nextRows.code j) = takeDigits ⋯ (S.nextRows.code k)',
 'S.centerList w j = S.centerList w k ↔ takeDigits ⋯ (S.nextRows.code j) = takeDigits ⋯ (S.nextRows.code k)',
 'S.centralEq w j k ∧ S.terminalEq j k ↔ j = k',
 'Nat.card (Refinements (S.projected w ⋯) (S.projected w ⋯) j) = S.B ^ (u - t)',
 'S.u = S.r → Function.Injective (S.centerList w)',
 'Nat.card { k // S.centralEq w k j } = S.B',
 'ToralAbC.Balanced (S.words.letters w)',
 'rowLabel ((S.words.instruction.perm w) (i, j)) = S.read w j i',
 '↑s * ↑W.ratio = Scale.rows (n + 1) u',
 '↑W.c = ↑J₀ * (2 * Scale.p (n + 1) ^ 2 * (4 * Scale.E (n + 1)) * ↑s ^ 2)',
 'Fintype.card { i // W.letters w (i, j) = x } = T.k / ↑s',
 '(List.ofFn fun i => rowLabel ((W.instruction.perm w) (i, j))) = T.columnList w j',
 'Function.Injective (T.columnList w)',
 'Nat.card (Refinements (T.projected w ⋯) (T.centerList w) j) = 2 ^ (4 * Scale.E (n + 1))',
 'Nat.card (Refinements (T.centerList w) (T.columnList w) j) = Scale.size (n + 1) ^ (u - r)']:
 assert expr in short,expr
defs=re.findall('^#print (.+)$',P('checks/Types.lean').read_text(),re.M)
assert len(defs)==56
for d in defs:assert 'def '+d in typed or 'structure '+d in typed,d
assert set(names)<=set(re.findall('^#check @(.+)$',P('checks/Types.lean').read_text(),re.M))
print('PASS actual grid, margins, ordered reads, uniform counts, inherited and central prefixes, both width cases, declarations printed',len(defs))
for path in ('providers.tsv','provider-objects.tsv','modules-order'):
 assert P(path).read_bytes().startswith(P('../Graded',path).read_bytes())
print('PASS literal endpoint types and byte-identical prefix for every carried source and object identity')

assert sha('../Graded/SHA256SUMS')=='df980af73c17891d7839c773de116f60b4a1ee12278dabbbead82a2efe6a3878'
assert P('carried-providers.tsv').read_bytes().startswith(P('../Graded/public-providers.tsv').read_bytes())
assert sum(int(row[2]) for row in table('lengths.tsv'))==924
assert sum(int(row[3]) for row in table('lengths.tsv'))==34976
assert sum(int(n) for n in re.findall('^input [A-Za-z]+, ([0-9]+) declarations',named,re.M))==207
assert len(table('provider-objects.tsv'))==13495
print('PASS retained Graded manifest, provider order, 924 source lines, 34976 source bytes, 207 kernel declarations')
