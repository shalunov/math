"""Strict incremental audit of new modules only. Use source ./env."""
import os, re, sys, hashlib, json, shutil, subprocess, concurrent.futures
from pathlib import Path as P
assert __debug__
w=P(__file__).resolve().parent
src=w/'src'
obj=w/'checked/obj'
log=w/'checked/receipts'
for p in (obj,log): p.mkdir(parents=True,exist_ok=True)
frozen=w.parent/'degree/checked/receipts/manifest.json'
def sha(f): return hashlib.sha256(P(f).read_bytes()).hexdigest()
def git(f): return hashlib.sha1(b'blob '+str(f.stat().st_size).encode()+b'\0'+f.read_bytes()).hexdigest()
assert sha(frozen)=='d0c34aca20fc4c57e086ededb6df2d2bd12641e432066c010cebdf32b30dd68d'
old=json.loads(frozen.read_bytes())
flags=old['flags']
assert flags==['lean','-t0','-j1','-DwarningAsError=true']
env=dict(os.environ,LEAN_PATH=f"{obj}:{w}/donor/obj:"+old['LEAN_PATH']+':'+str(w/'force/obj')+':'+os.environ['BATPATH']+':'+P('@ORIGINAL_WORKSPACE_ROOT@/leanpath').read_text().strip(),LEAN_NUM_THREADS='1')
prefix=P(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
lib=prefix/'lib/lean'
for cmd,key in [('lean','compiler_sha256'),('leanchecker','checker_sha256')]:
 assert sha(shutil.which(cmd))==old[key]
def run(cmd,label):
 f=log/label
 assert not f.exists(),f
 p=subprocess.run(cmd,capture_output=True,env=env,text=True)
 f.write_text('LEAN_PATH='+env['LEAN_PATH']+'\n$ '+repr(cmd)+'\n'+p.stdout+p.stderr+'\nexit '+str(p.returncode)+'\n')
 if p.returncode:print(f,(p.stdout+p.stderr)[-1400:],flush=True)
 p.check_returncode()
 return p.stdout
def declarations(data):
 th,df,ns=[],[],[]
 for line in data.splitlines():
  if line.startswith('namespace '):ns.append(line.split()[1])
  if line.startswith('end '):assert ns.pop()==line.split()[1]
  m=re.match(r'^(?:noncomputable )?(theorem|lemma|def|abbrev|structure) (\S+)',line)
  if m:
   assert ns
   (th if m[1] in ('theorem','lemma') else df).append('.'.join([*ns,m[2]]))
 assert not ns and th+df
 return th,df
files={f.stem:f for f in sorted(src.glob('*.lean'))}
imports={m:re.findall(r'^import (\w+)$',f.read_text(),re.M) for m,f in files.items()}
def resolved(m):
 if m in files:return obj/(m+'.olean')
 return next(b/(m+'.olean') for b in [*map(P,env['LEAN_PATH'].split(':')[1:]),lib] if (b/(m+'.olean')).is_file())
def process(m):
 f=files[m]
 before=sha(f)
 o=resolved(m)
 data=f.read_text()
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',data),m
 assert 'set_option autoImplicit false' in data and 'set_option warningAsError true' in data
 deps={n:resolved(n) for n in ['Init',*imports[m]]}
 th,df=declarations(data)
 assert imports[m]
 info=log/(m+'.json')
 paths={n:str(y) for n,y in deps.items()}
 digests={n:sha(y) for n,y in deps.items()}
 if info.exists():
  a=json.loads(info.read_text())
  assert a['source_sha256']==before and a['object_sha256']==sha(o) and a['imports']==digests and a['paths']==paths
  for n,v in a['receipts'].items(): assert sha(log/n)==v
  return a
 x=run(['lean','--deps','-R',str(src),str(f)],m+'.deps.log')
 assert set(x.splitlines())==set(paths.values()),(x,paths)
 assert not run(flags+['-R',str(src),'-o',str(o),str(f)],m+'.compiler.log').strip()
 assert run(['leanchecker','-v',m],m+'.kernel.log').strip()=='replaying '+m
 assert sha(f)==before and all(sha(y)==digests[n] for n,y in deps.items())
 a=dict(module=m,source=str(f),source_git_blob=git(f),source_sha256=before,bytes=f.stat().st_size,
   object=str(o),object_sha256=sha(o),imports=digests,paths=paths,theorems=th,definitions=df,
   receipts={m+k:sha(log/(m+k)) for k in ['.deps.log','.compiler.log','.kernel.log']})
 info.write_text(json.dumps(a,indent=2)+'\n')
 print(m,len(th),len(df),'verified',flush=True)
 return a
def ordered(todo):
 out=[]
 def visit(m):
  if m not in files or m in out:return
  for y in imports[m]: visit(y)
  out.append(m)
 for m in todo:visit(m)
 return out
def check(todo):
 order=ordered(todo)
 futures={}
 def do(m):
  for n in imports[m]:
   if n in files:futures[n].result()
  return process(m)
 with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
  for m in order:futures[m]=pool.submit(do,m)
  return [futures[m].result() for m in order]
if __name__=='__main__':
 check(sys.argv[1:] or files)
