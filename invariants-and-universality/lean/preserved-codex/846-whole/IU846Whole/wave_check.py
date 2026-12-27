from pathlib import Path
from datetime import datetime,timezone
import hashlib,subprocess,json,shlex,sys
now=lambda:datetime.now(timezone.utc).isoformat()
digest=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
flags=['--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
def run(log,args,inputs,artifacts=[]):
 with open(log,'a',encoding='utf-8') as f:
  print(now(),shlex.join(args),file=f)
  for p in inputs:print(digest(p),p,file=f)
  f.flush()
  result=subprocess.run(args,stdout=f,stderr=subprocess.STDOUT)
  print(now(),'exit',result.returncode,file=f)
  if result.returncode:raise RuntimeError(log)
  for p in artifacts:print(digest(p),p,file=f)
  print('',file=f)

import re,os
os.environ['LEAN_PATH']=str(Path('waveOut').resolve())+':'+os.environ['LEAN_PATH']
order=[]
def dfs(m):
 if m in order or not Path('wave',m+'.lean').exists():return
 for k in re.findall(r'^import (\w+)',Path('wave',m+'.lean').read_text(),re.M):dfs(k)
 order.append(m)
dfs(sys.argv[1])
assert order
Path('waveOrder.txt').write_text(''.join(x+'\n' for x in order))
for m in order:
 p='wave/'+m+'.lean';o='waveOut/'+m+'.olean'
 l='waveLogs/'+m
 def checked(f,items):
  if not Path(l+f).exists(): return False
  t=Path(l+f).read_text()
  assert all(digest(a)+' '+a in t for a in items) and 'exit 0' in t,m
  return True
 if not checked('.strict',[p,o]):
  print('strict',m,flush=True)
  run(l+'.strict',['lean',*flags,'-R','wave','-o',o,p],[p],[o])
 if not checked('.kernel',[o]):
  print('kernel',m,flush=True)
  run(l+'.kernel',['leanchecker','-v',m],[o])
print('checked',len(order),flush=True)
