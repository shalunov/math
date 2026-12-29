"""Strict clean rebuild of all local modules against only the public dependencies."""
import pathlib, os, subprocess, hashlib, sys, concurrent.futures
from pathlib import Path
root = Path.cwd()
out = root/'scratch/isolated'
(out/'PFJ').mkdir(exist_ok=True, parents=True)
for p in Path('obj').iterdir():
 if p.name!='PFJ' and not (out/p.name).exists(): (out/p.name).symlink_to(p.resolve())
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(out)]+[p for p in env['LEAN_PATH'].split(os.pathsep) if '/deps/mathlib/' in p])
flags = ['--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
mods = Path('pfj/modules.txt').read_text().split()
assert sorted(mods)==sorted(p.stem for p in Path('pfj/PFJ').glob('*.lean'))
def check(mod):
 src = 'PFJ/'+mod+'.lean'
 h = hashlib.sha256(Path('pfj',src).read_bytes()).hexdigest()
 res = subprocess.run(['lean',*flags,'-o',str(out/'PFJ'/(mod+'.olean')),src],
   cwd='pfj',env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 if res.stdout: print(res.stdout.decode(),flush=True)
 res.check_returncode()
 print(mod,h,'exit 0',flush=True)
print(subprocess.check_output(['lean','--version']).decode().strip(),flush=True)
print(' '.join(flags),flush=True)
done=set()
with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.getenv('JOBS','2'))) as pool:
 pending={}
 while len(done)<len(mods):
  for name in mods:
   if name in done or name in pending: continue
   deps={s[11:].strip() for s in Path('pfj/PFJ',name+'.lean').read_text().splitlines() if s.startswith('import PFJ.')}
   if deps <= done: pending[name]=pool.submit(check,name)
  assert pending
  ready,_=concurrent.futures.wait(list(pending.values()),return_when=concurrent.futures.FIRST_COMPLETED)
  for name,job in list(pending.items()):
   if job in ready:
    job.result()
    done.add(name)
    del pending[name]
res = subprocess.run(['lean',*flags,'Audit.lean'], cwd='pfj',env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
res.check_returncode()
assert res.stdout==Path('pfj/receipts/axioms.txt').read_bytes()
print('Clean build and named axiom report matched',len(done),'modules')
