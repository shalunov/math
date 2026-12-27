import csv,os,subprocess,hashlib,concurrent.futures as cf
from pathlib import Path
mod={r['module']:r for r in csv.DictReader(Path('metadata/math.tsv').open(),delimiter='\t')}
done=set()
Path("checks/math").mkdir(exist_ok=True)
for m,r in mod.items():
 p=Path("mathsrc",r["path"])
 b=p.read_bytes()
 assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==r['git_blob'],m
 o=Path("obj",r['path']).with_suffix('.olean')
 o.parent.mkdir(exist_ok=True,parents=True)
 if o.exists() and Path('checks/math',m+'.exit').read_text()=='0\n':done.add(m)
def compile_one(m):
 p=mod[m]['path']
 o=Path('obj',p).with_suffix('.olean')
 cmd=['lean','-t','0','-DwarningAsError=true','-R','mathsrc','-o',str(o),'mathsrc/'+p]
 log=Path("checks/math",m+'.log')
 with log.open('w') as f:
  print(' '.join(cmd),file=f,flush=True)
  code=subprocess.run(cmd,stdout=f,stderr=f).returncode
 Path("checks/math",m+'.exit').write_text(str(code)+'\n')
 if code:
  print(log.read_text()[:1500],flush=True);raise RuntimeError(m)
 print("ok",m,flush=True)
todo=set(mod)-done
running={}
with cf.ThreadPoolExecutor(max_workers=3) as jobs:
 while todo or running:
  for m in mod:
   if len(running)>=3:break
   if m in todo and all(n in done for n in mod[m]['imports'].split(',') if n):
    running[jobs.submit(compile_one,m)]=m
    todo.remove(m)
  assert running
  for f in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
   f.result()
   done.add(running.pop(f))
print('Mathlib closure',len(done))
