#!/usr/bin/env python3
"""Run in an extracted package with a pinned Mathlib LEAN_PATH and stock Lean on PATH."""
from pathlib import Path
import csv, os, re, hashlib, subprocess as sp, shlex, concurrent.futures as cf, sys, json, time
def sha(p):
 return hashlib.sha256(p.read_bytes()).hexdigest()
def table(p):
 with open(p) as f: return list(csv.DictReader(f,delimiter='\t'))
def path(d,n,ext='.olean'): return Path(d,n.replace('.','/')+ext)
def check(b,m):
 if not b: raise ValueError(m)
def rows(p,xs): p.write_text(''.join(x+'\n' for x in xs))
def call(f,*args):
 print('$',shlex.join(map(str,args)),file=f,flush=True)
 r=sp.run(args,stdout=f,stderr=sp.STDOUT)
 print('exit',r.returncode,file=f,flush=True)
 r.check_returncode()
v=sp.check_output(['lean','--version'],text=True).strip()
check('eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v,v)
flags='--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'.split()
logs=Path('logs')
out=Path('run')
for d in (logs,out): d.mkdir(exist_ok=True)
pub={r['module']:r for r in table('audit/public.tsv')}
orig={r['module']:r for r in table('audit/retained.tsv')}
rx='IU931MeasureCategory'
sources={rx:Path('project/IU931IndependentTransfer.lean')}
check(sha(sources[rx])==Path('setup/independent.sha256').read_text().split()[0],rx)
for n,r in orig.items():
 sources[n]=path('project',n,'.lean')
 check(sha(sources[n])==r['sha256'],n)
for n,r in pub.items():
 p=Path(r['path'])
 check(p==path('provider',n,'.lean') and sha(p)==r['source_sha256'],n)
 b=p.read_bytes()
 check(hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()==r['git_blob'],n)
check(len(sources)==85 and len(pub)==269,'unexpected source inventory')
check(sha(Path('setup/IUCountableNovikovJointTree.json'))=='4cb3776b97cb8aca48b7b55bd56af5088fea57562871b165c4c2fda5fd72b74d','public module setup')
mp=os.environ['MATHLIB_LEAN_PATH']
pp=os.environ.get('PUBLIC_PATH')
if not pp:
 pp=str(Path('public-build').resolve())
 os.environ['LEAN_PATH']=mp+':'+pp
 for n in Path('setup/public-order').read_text().splitlines():
  p=Path(pub[n]['path']);o=path(pp,n);o.parent.mkdir(exist_ok=True,parents=True)
  setup=['--setup=setup/'+n+'.json'] if n=='IUCountableNovikovJointTree' else []
  with (logs/(n+'.public.log')).open('w') as f:
   call(f,'lean','--trust=0','-j2',*setup,'-R','provider','-o',o,p)
else:
 for n,r in pub.items():
  obj=next((p for x in pp.split(':') if (p:=path(x,n)).is_file()),None)
  check(obj and sha(obj)==r['object_sha256'],n)
os.environ['LEAN_PATH']=mp+':'+pp+':'+str(out.resolve())
for x in os.environ['LEAN_PATH'].split(':')[:-1]:
 for n in sources: check(not path(x,n).exists(), 'shadowing: '+x+'/'+n)
deps={n:re.findall(r'^import (\S+)',p.read_text(),re.M) for n,p in sources.items()}
order=[];roots=[]
def visit(n):
 if n in order or n in roots:return
 if n not in sources:
  roots.append(n);return
 for m in deps[n]:visit(m)
 order.append(n)
for n in sources:visit(n)
rows(logs/'order',order);rows(logs/'roots',roots)
def build(n):
 p=sources[n];obj=path(out,n);log=logs/(n+'.log')
 opts=['--setup=setup/transfer.json'] if n==rx else []
 start=time.monotonic()
 with log.open('w') as f:
  print('LEAN_PATH='+os.environ['LEAN_PATH'],file=f)
  print(sha(p),p,file=f)
  if opts:print(sha(Path('setup/transfer.json')),'setup/transfer.json',file=f)
  call(f,'lean','--version')
  call(f,'lean',*flags,*opts,'--deps',p)
  call(f,'lean',*flags,*opts,'-R','project','-o',obj,p)
  print(sha(obj),obj,file=f)
  call(f,'leanchecker','-v',n)
  print('success',file=f)
 check('replaying '+n in log.read_text(),n)
 print(time.strftime('%H:%M:%S'),n,'OK',round(time.monotonic()-start,2),flush=True)
done=set();jobs={}
with cf.ThreadPoolExecutor(max_workers=4) as pool:
 while len(done)<len(sources):
  for n in order:
   if len(jobs)>=4:break
   if n in done or n in jobs.values():continue
   if any(m in sources and m not in done for m in deps[n]):continue
   jobs[pool.submit(build,n)]=n
  check(jobs,'stalled build')
  for job in cf.wait(jobs,return_when=cf.FIRST_COMPLETED)[0]:
   n=jobs.pop(job)
   try:job.result()
   except Exception:
    print(n,'failed, see',logs/(n+'.log'),flush=True)
    raise
   done.add(n)
print(len(done),'project modules compiled and replayed individually')
