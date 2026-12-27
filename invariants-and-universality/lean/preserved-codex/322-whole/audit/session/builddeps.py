from pathlib import Path as P
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
import subprocess as sp,json,shlex,hashlib,time
data=json.load(open('new.json'))
log=P('receipts')
def built(m):return data[m]['obj'] or ((log/(m+'.exit')).is_file() and (log/(m+'.exit')).read_text().strip()=='0' and P('build',m+'.olean').is_file())
def run(m):
 cmd=['lean','--trust=0','-j1','-DwarningAsError=true','-R','src','-o','build/'+m+'.olean','src/'+m+'.lean']
 with (log/(m+'.log')).open('wb') as out:
  rc=sp.run(cmd,stdout=out,stderr=sp.STDOUT).returncode
 (log/(m+'.exit')).write_text(str(rc)+'\n')
 print(m,rc,flush=True)
 if rc:print((log/(m+'.log')).read_text()[:420],flush=True)
 return rc
todo={m for m in data if not built(m)}
running={};done=set(data)-todo
with ThreadPoolExecutor(max_workers=4) as pool:
 while todo or running:
  for m in data:
   if len(running)>=3:break
   if m in todo and all(p not in data or p in done for p in data[m]['deps']):
    todo.remove(m)
    running[pool.submit(run,m)]=m
  if not running:break
  for job in wait(list(running),return_when=FIRST_COMPLETED).done:
   m=running.pop(job)
   if job.result()==0:done.add(m)
print('success',len(done),'total',len(data),'remaining',len(data)-len(done))
if len(data)!=len(done):raise SystemExit(1)
