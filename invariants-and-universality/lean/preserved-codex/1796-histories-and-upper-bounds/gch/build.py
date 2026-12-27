from plan import *
import concurrent.futures as cf
def build(n):
 r=order[n];f=r['object'].resolve()
 if r['role']=='dependency':
  p=P('gch/src',n+'.lean')
  lg=P('gch/logs',n+'.log')
  assert sha(p.read_bytes())==r['sha256'] and git(p.read_bytes())==r['git_blob']
  if not f.exists():
   cmd=['lean','--trust=0','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true','-o',str(f),p.name]
   with lg.open('x') as o:
    print('+',' '.join(cmd),file=o,flush=True)
    rc=subprocess.run(cmd,cwd='gch/src',stdout=o,stderr=subprocess.STDOUT).returncode
    print('exit',rc,file=o)
   if rc:raise RuntimeError(n+' '+lg.read_text()[:700])
   print('compiled missing',n,flush=True)
  assert lg.read_text().endswith('exit 0\n')
  r['log']=sha(lg.read_bytes())
 r['local']=sha(f.read_bytes())
 if r['local']!=r['object_sha256']: print('distinct object hash',n,flush=True)
pending=set(order);done=set();jobs={}
with cf.ThreadPoolExecutor(3) as pool:
 while pending or jobs:
  for n in order:
   if n in pending and all(i in done or i not in order for i in order[n]['imports'].split(',')) and (order[n]['role']!='dependency' or P('gch/src',n+'.lean').is_file()):
    pending.remove(n);jobs[pool.submit(build,n)]=n
  if not jobs:break
  for j in cf.wait(jobs,return_when=cf.FIRST_COMPLETED).done:
   j.result();done.add(jobs.pop(j))
print(len(done),'available,',len(pending),'missing')
if pending:sys.exit(2)
with open('gch/closure.tsv','w') as o:
 def line(*args):print(*args,sep='\t',file=o)
 line('module','pin','path','git','sha256','role','object_sha256','direct_imports','strict_log_sha256','public_object_sha256')
 for n,r in order.items():
  line(n,r['revision'],r['source'],r['git_blob'],r['sha256'],r['role'],r['local'],r['imports'],r.get('log','-'),r['object_sha256'])
