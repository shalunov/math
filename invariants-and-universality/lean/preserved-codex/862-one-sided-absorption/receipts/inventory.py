from pathlib import Path
from collections import Counter
import hashlib,sys,os,shutil,subprocess
def sha(f):
 with f.open('rb') as stream:
  return hashlib.file_digest(stream, 'sha256').hexdigest()
def save(p,s):
 if '--write' in sys.argv:
  with Path(p).open('x') as f:f.write(s)
 elif '--verify' in sys.argv: assert Path(p).read_bytes()==s.encode(),p
def gitblob(f):
 b=f.read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
r=Path('receipts')
bindings=subprocess.check_output([sys.executable,'-B','gate/check_bindings.py'])
assert bindings==Path('gate/bindings.tsv').read_bytes()
assert sha(Path('gate/bindings.tsv'))=='c222e0c614815bd812067ff61d6cfda9502228750e86a85892d0fd6b4a11b9d8'
save(r/'bindings-after.tsv',bindings.decode())
print("Original dependency comparison OK",len(bindings.splitlines())-1)
audit=(r/'audit.log').read_text().splitlines()
assert audit[-1]=='exit 0'
modlist=[x.split('\t')[1] for x in audit if x.startswith('IMPORT\t')]
axs=Counter(x.split('\t')[1] for x in audit if x.startswith('AXIOMS\t'))
deps={x.split('\t')[2]:x.split('\t')[1] for x in audit if x.startswith('CLOSURE\t')}
assert len(deps)==10133 and len(modlist)==3600
assert not any('FullHistoryNaturalAD' in x for x in deps)
assert not any('IU872' in x for x in modlist)
for n in ['IU822Internal.printed_diagonal_evaluation_8_2_2_internal_with_fair_coin',
 'IU862.Native.Arithmetic.printed_determination_by_finite_marginals_8_6_1',
 'IU862.Native.absorption_iff_of_sections','IU862.Native.printed_reverse_strict_of_ad',
 'IU862.Native.Iteration.actual_finite_marginals','IU862.Native.Iteration.actual_countable_pushforward',
 'IU862.Native.Bridge.uniform_sections_of_representation',
 'IU862.Native.Bridge.one_sided_absorption_scope']:
 assert n in deps,n
print("Audit",len(modlist),"imports",len(deps),"declarations in terminal closure",len(set(deps.values())),"origin modules",sum(axs.values()),"new declarations")
names={f.stem for f in Path('src').glob('*.lean')}
assert names==set(axs)=={p.stem for p in Path('lib').glob('*.olean')}
assert len(names)==47
result=['order\tmodule\tsource\tbytes\tsource_sha256\tsource_git_blob\tobject\tobject_sha256\tdecl_count\tcompile_log_sha256\tkernel_log_sha256\timports']
ordered=[]
def visit(n):
 if n in ordered:return
 if n not in names:
  assert n in ('IU822FairWhole','IU861NativePrinted')
  return
 f=Path('src')/(n+'.lean')
 b=Path('lib')/(n+'.olean')
 imports=[s.split()[1] for s in f.read_text().splitlines() if s.startswith('import ')]
 for imp in imports:visit(imp)
 c=r/(n+'.compile.log')
 k=r/(n+'.kernel.log')
 sh=[sha(p)+'  '+str(p) for p in (f,b)]
 assert (r/(n+'.sha256')).read_text().splitlines()==sh
 run=c.read_text().splitlines()
 assert run[0].strip()==f'lean -t0 -j1 -DautoImplicit=false -DwarningAsError=true -R src -o {b} {f}'
 assert run[1].encode()+b'\n'==Path('gate/version.txt').read_bytes()
 assert run[2:]==[sh[0],'exit 0',sh[1]],n
 assert k.read_text().splitlines()==['leanchecker --verbose '+n,'replaying '+n,'exit 0'],n
 ordered.append(n)
 result.append('\t'.join(map(str,[len(ordered),n,f,f.stat().st_size,sha(f),gitblob(f),b,sha(b),axs[n],sha(c),sha(k),','.join(imports)])))
visit('IU862Reduction')
assert set(ordered)==names
save('source-order.tsv','\n'.join(result)+'\n')
print("Strict new builds, raw kernel checks and source-object pairs",len(names))
tool=Path(shutil.which('lean')).parent.parent
roots=[Path(x).absolute() for x in os.environ['LEAN_PATH'].split(':')]+[tool/'lib/lean']
files=['module\tbytes\tsha256\tpath']
for n in ['lean','leanchecker']:
 f=tool/'bin'/n
 files.append(f'tool.{n}\t{f.stat().st_size}\t{sha(f)}\t{f}')
size=0
for n in modlist:
 assert all(c not in n for c in '/\\')
 rel=Path(*n.split('.')).with_suffix('.olean')
 f=next((d/rel for d in roots if (d/rel).is_file()),None)
 assert f,n
 if n in names:assert f==Path('lib').absolute()/rel
 for suf in ('','.server','.private'):
  p=Path(str(f)+suf)
  if not p.is_file():continue
  size+=p.stat().st_size
  files.append(f'{n}{suf}\t{p.stat().st_size}\t{sha(p)}\t{p}')
save(r/'import-objects.tsv','\n'.join(files)+'\n')
print('Import inventory',len(files)-3,'objects and visibility parts',size,'bytes')
print('Marker',sha(Path('return-marker.txt')))
