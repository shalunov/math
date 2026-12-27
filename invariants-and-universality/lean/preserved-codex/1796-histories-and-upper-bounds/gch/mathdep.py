import re,os,hashlib,subprocess
from pathlib import Path as P
math=P('@ORIGINAL_WORKSPACE_ROOT@/mathlib')
root=math/'.lake/build/lib/lean'
pins='56a005855ea17e0b0958f73ec801ae140b0a1679'
assert subprocess.check_output(['git','-C',str(math),'rev-parse','HEAD']).decode().strip()==pins
mods={}
def visit(n):
 if not n.startswith('Mathlib.') or n in mods:return
 stem=n.replace('.','/')
 if (root/(stem+'.olean')).is_file():return
 path=math/(stem+'.lean')
 assert path.read_bytes()==subprocess.check_output(['git','-C',str(math),'show',pins+':'+stem+'.lean'])
 for m in re.findall(r'^(?:public |meta |private |all )*import (?:all )?([A-Za-z0-9._]+)',path.read_text(),re.M):visit(m)
 mods[n]=stem
for p in P('gch/src').glob('*.lean'):
 for n in re.findall(r'^import (Mathlib\.[\w.]+)',p.read_text(),re.M):visit(n)
print(list(mods))
base=P('gch/library').resolve()
for n,stem in mods.items():
 f=base/(stem+'.olean')
 p=base
 for part in stem.split('/')[:-1]:
  p=p/part
  p.mkdir(exist_ok=True,parents=True)
  for item in (root/p.relative_to(base)).iterdir():
   key=(p/item.name).relative_to(base).as_posix()
   if not any(i.startswith(key+'/') for i in mods.values()) and not (p/item.name).exists():(p/item.name).symlink_to(item)
 if not f.exists():
  cmd=['lean','--trust=0','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true','-o',str(f),stem+'.lean']
  with P('gch/logs',n+'.log').open('x') as o:
   print('+',' '.join(cmd),file=o,flush=True)
   rc=subprocess.run(cmd,cwd=math,stdout=o,stderr=subprocess.STDOUT).returncode
   print('exit',rc,file=o)
  assert not rc
