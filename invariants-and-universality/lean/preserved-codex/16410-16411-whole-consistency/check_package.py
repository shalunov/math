"""Run in an extracted package, with optional public repository or original proof object validation."""
from pathlib import Path
import sys,os,hashlib,subprocess,json,re,csv,argparse
if not __debug__: raise RuntimeError('Use Python without optimization')
parser=argparse.ArgumentParser()
parser.add_argument('--repo',type=Path)
parser.add_argument('--original-objects',action='store_true')
o=parser.parse_args()
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(*a):return subprocess.check_output(['git','-C',str(o.repo),*a])
def read(p):return list(csv.DictReader(open(p),delimiter='\t'))
base='f22da242cfeaf42db4f04429fd715700e8a617b3'
if o.repo:
 tree={s.split('\t')[1]:s.split()[2] for s in git('ls-tree','-r',base,'--','invariants-and-universality/lean').decode().splitlines()}
 c,p,h,d,l=Path('inputs/manuscript-pin.txt').read_text().split()
 b=git('show',c+':'+p)
 assert c=='6fcbf322f7427c66d562949b1380a8b2cf5c36c9' and blob(b)==h and len(b)==int(l) and sha(b)==d
 assert Path('inputs/manuscript-lines.txt').read_text().splitlines()==[str(i)+' '+line for i,line in enumerate(b.decode().splitlines()[3778:3791],3779)]
 print('PASS manuscript',c,h,d)
assert Path('inputs/Toolchain/lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0'
assert {r['name']:r['rev'] for r in json.loads(Path('inputs/Toolchain/lake-manifest.json').read_text())['packages']}['mathlib']=='56a005855ea17e0b0958f73ec801ae140b0a1679'
for line in Path('SHA256SUMS').read_text().splitlines():
 h,p=line.split('  ',1)
 assert sha(Path(p).read_bytes())==h,p
print('PASS package hashes and toolchain')
r=read('source-order.tsv')
prior={x['module']:x for x in read('inputs/Binding/closure.tsv')}
shapes={}; deps={}; new=[]; names=[]; allstock=[]
joint=Path('checks/joint/named.kernel').read_text()
assert 'Replaying 451 new declarations at trust level zero' in joint and joint.endswith('exit=0\n')
for x in r:
 m=x['module'];p=Path(x['source']);b=p.read_bytes();s=b.decode();stage=x['stage']
 assert sha(b)==x['sha256'] and blob(b)==x['blob'] and len(b)==int(x['bytes']),m
 assert p.as_posix()==stage+'/'+m.replace('.','/')+'.lean'
 imports=re.findall(r'^(?:(?:public|private|meta|all) )*import ([a-zA-Z0-9._]+)',s,re.M)
 assert imports==x['imports'].split(),m
 imps={a for a in imports if not a.startswith(('Mathlib.','Lean.','Std.','Aesop','Batteries.'))}
 assert imps<=deps.keys() and m not in deps,(m,imps-deps.keys())
 deps[m]=imps
 shapes[stage]=1+shapes.get(stage,0)
 if o.original_objects:
  ole=m.replace('.','/')+'.olean'
  q=next(Path(t,ole) for t in os.environ['LEAN_PATH'].split(':') if Path(t,ole).is_file())
  assert sha(q.read_bytes())==x['object'],m
 if stage=='public' and o.repo:assert tree[x['path']]==x['blob'],m
 if stage=='original':
  assert prior[m]['git_blob']==x['blob'] and prior[m]['stage']=='new'
  assert x['object'] in Path('inputs/Binding/strict.log').read_text()
 if stage!='src':continue
 new.append(m)
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s),m
 ns=re.search(r'^namespace (\S+)',s,re.M)[1]
 th=[ns+'.'+n for n in re.findall(r'^theorem (\S+)',s,re.M)]
 names.extend(th)
 strict,=list(Path('checks').glob('*/'+m+'.strict'))
 d=strict.parent
 k=(d/(m+'.kernel')).read_text()
 assert x['object'] in k and x['object'] in strict.read_text() and sha(b) in strict.read_text(),m
 assert 'lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true' in strict.read_text()
 assert strict.read_text().count('exit=0')==2 and k.count('exit=0')==2,m
 assert 'leanchecker -v '+m in k and 'leanchecker-paranoid -v '+m in k
 a=(d/'axioms.log').read_text();l=(d/'named.kernel').read_text()
 assert l.endswith('exit=0\n') and a.endswith('exit=0\n') and (d/'scope.md').is_file()
 for n in th:
  hit='PASS Lean.Kernel.Environment.replay '+n+' with unchanged type and proof'
  assert hit in joint and hit in l,(m,n)
  if "'"+n+"' does not depend on any axioms" in a:continue
  v=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",a)
  assert v and set(x.strip() for x in v.group(1).split(','))<={'propext','Classical.choice','Quot.sound'},n
assert shapes=={'public':499,'original':5,'src':58},shapes
assert new==Path('new.txt').read_text().split()
assert len(names)==len(set(names))==262 and names==Path('checks/joint/theorems.txt').read_text().split()
for p in Path('checks').glob('*/stock-only.log'):allstock+=p.read_text().splitlines()[1:]
assert sorted(names)==sorted(allstock)
assert Path('checks/joint/dependencies.log').read_text().endswith('PASS dependency and stock-axiom checks\nexit=0\n')
used={'BeyondMetrizableComplete16411','NetCompleteness16410'}
for m in reversed(list(deps)):
 if m in used:used.update(deps[m])
assert used==set(deps)
print('PASS exact import closure',shapes,'all modules used')
if o.repo: print('PASS all public sources at',base)
if o.original_objects:print('PASS all original checked object hashes')
print('PASS strict, kernel, named, stock-only records for',len(names),'theorems')
