#!/usr/bin/env python3
"""Check the point delta with the original provenance and optional exact objects."""
import argparse,csv,hashlib,os,subprocess,sys,re,tempfile
from pathlib import Path
if not __debug__:raise SystemExit("Use normal Python without -O")
d=Path(__file__).resolve().parent
p=d.parent/'windows'
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def read(f):return list(csv.DictReader(f.open(),delimiter='\t'))
def run(cmd,cwd,env=None):
 r=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 if r.returncode:print(r.stdout.decode()[-2000:]);r.check_returncode()
 return r.stdout
ap=argparse.ArgumentParser()
ap.add_argument('--objects',type=Path,action='append',default=[],help='Exact provider directories, in Lean path order including the window, counting, chart, arity and extension modules')
ap.add_argument('--replay',action='store_true')
ap.add_argument('--stock-path')
a=ap.parse_args()
extra=[arg for o in a.objects for arg in ('--objects',str(o.resolve()))]
print(run([sys.executable,'verify.py',*extra],p).decode().strip())
for line in (d/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split('  ',1)
 assert digest==sha(d/name),name
orig=read(p/'sources.tsv')
seen={r['module'] for r in orig}
if a.objects:
 for r in orig:
  if r['module']=='AuditWindow1636':continue
  sub=r['module']+'.olean'
  f=next(o/sub for o in a.objects if (o/sub).exists())
  assert sha(f)==r['object_sha256'],f
rows=read(d/'sources.tsv')
order=(d/'order.txt').read_text().split()
assert len(order)==10 and [r['module'] for r in rows]==order+['AuditPoint1636']
edges=[]
def audit(raw):
 assert 'Checked 81 declarations in 10 new modules.' in raw
 assert "'IU.Model1636.Extension.successive_point' depends on axioms: [propext, Classical.choice, Quot.sound]" in raw
 names=set()
 for s in raw.splitlines():
  if s.split('\t')[0] in order:
   m,n,ax=s.split('\t')
   assert n not in names and ax.startswith('#[') and ax.endswith(']')
   names.add(n)
   assert set(ax[2:-1].split(', '))<={'','propext','Classical.choice','Quot.sound'}
 assert len(names)==81 and 'sorryAx' not in raw
for r in rows:
 m=r['module']
 f=d/'src'/(m+'.lean')
 assert m not in seen and sha(f)==r['sha256'] and r['kernel_exit']==r['strict_exit']=='0'
 code=re.sub(r'/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*"','',f.read_text(),flags=re.S)
 assert not re.search(r'\b(?:sorry|axiom|admit|native_decide|unsafe|implemented_by)\b',code),m
 for line in f.read_text().splitlines():
  if line.startswith('import '):
   n=line.split()[1]
   assert n in seen or n=='Lean.Util.CollectAxioms'
   edges.append(dict(module=m,direct_import=n))
 seen.add(m)
 log=(d/'receipts'/(m+'.log')).read_text()
 if m=='AuditPoint1636': audit(log)
 else:assert log=='',m
 assert (d/'receipts'/(m+'.kernel.log')).read_text().splitlines()==['replaying '+m]
assert edges==read(d/'direct-imports.tsv')
print("PASS. 10 point modules, 81 declarations, 11 paired receipts including audit.")
if not a.replay:raise SystemExit
if not a.objects or not a.stock_path:ap.error('Supply --objects and --stock-path for incremental replay')
stock=d.parent/'stock'
assert run(['lean','--githash'],stock).decode().strip()=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
assert any((Path(x)/'Mathlib').is_dir() and
 run(['git','rev-parse','HEAD'],Path(x).parents[3]).decode().strip()=='56a005855ea17e0b0958f73ec801ae140b0a1679'
 for x in a.stock_path.split(':') if x)
out=Path(tempfile.mkdtemp(prefix='iu1636-points-'))
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),*[str(o.resolve()) for o in a.objects],a.stock_path]))
print('New receipts in',out)
for r in rows:
 m=r['module']
 result=run(['lean','--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
  '-DwarningAsError=true','-o',str(out/(m+'.olean')),m+'.lean'],d/'src',env)
 (out/(m+'.log')).write_bytes(result)
 if m=='AuditPoint1636':audit(result.decode())
 rep=run(['leanchecker','-v',m],stock,env)
 (out/(m+'.kernel.log')).write_bytes(rep)
 assert 'replaying '+m in rep.decode().splitlines()
 print('PASS',m,flush=True)
