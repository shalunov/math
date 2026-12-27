"""Check exact pins and compile only missing direct/transitive dependencies of the new adapter."""
import csv, hashlib, pathlib, concurrent.futures, subprocess, os, sys
from pathlib import Path
os.chdir(Path(__file__).resolve().parents[1])
mod={r['module']:r for r in csv.DictReader(Path('metadata/closure.tsv').open(),delimiter='\t')}
Path('obj').mkdir(exist_ok=True)
Path('checks/imports').mkdir(exist_ok=True)
os.environ['LEAN_PATH']=str(Path('obj').resolve())+':original-workspace/IU4101/obj:original-workspace/IU4101-new/obj'
ready=set()
def dig(p):
 return hashlib.sha256(p.read_bytes()).hexdigest()
for m,r in mod.items():
 p=Path(r['local'])
 b=p.read_bytes()
 assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==r['git_blob'],m
 assert dig(p)==r['sha256'],m
 if r['existing']:
  assert Path(r['existing']).is_file()
  ready.add(m)
 elif Path('obj',m+'.olean').exists() and Path('checks/imports',m+'.exit').read_text().strip()=='0':
  ready.add(m)
if '--pre' in sys.argv:
 blocked={'Mathlib.Basic.ExistsUnique'}
 for m,r in mod.items():
  if set(r['imports'].split(',')) & blocked: blocked.add(m)
 mod={m:r for m,r in mod.items() if m not in blocked}
else: ready.add('Mathlib.Basic.ExistsUnique')
todo=set(mod)-ready
print("transitive dependency count",len(mod),"precompiled",len(ready),"compiling",len(todo),flush=True)
def compile_one(m):
 cmd=['lean','-t','0','-DwarningAsError=true','-R','imports','-o','obj/'+m+'.olean','imports/'+m+'.lean']
 log=Path('checks/imports',m+'.log')
 with log.open('w') as out:
  print(' '.join(cmd),file=out,flush=True)
  p=subprocess.run(cmd,stdout=out,stderr=out)
 Path('checks/imports',m+'.exit').write_text(str(p.returncode)+'\n')
 if p.returncode:
  print(log.read_text()[:1200],flush=True);raise RuntimeError(m)
 print("ok",m,flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as jobs:
 running={}
 while todo or running:
  for m in mod:
   if len(running)>=3:break
   if m in todo and all(n in ready for n in mod[m]['imports'].split(',') if n):
    running[jobs.submit(compile_one,m)]=m
    todo.remove(m)
  assert running, sorted(todo)
  for f in concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED).done:
   f.result()
   ready.add(running.pop(f))
with Path('metadata/objects.tsv').open('w') as f:
 print('module\tobject\tsha256',file=f)
 for m,r in mod.items():
  p=Path(r['existing'] or 'obj/'+m+'.olean')
  print(m,p,dig(p),sep='\t',file=f)
print('all imports ready')
