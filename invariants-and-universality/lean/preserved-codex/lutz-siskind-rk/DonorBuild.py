from pathlib import Path
import subprocess,time,hashlib,os,sys,concurrent.futures as cf
R=Path(__file__).resolve().parent
def log(s):
 print(s,flush=True)
 with (R/'receipts/DonorRun.txt').open('a') as f:print(s,file=f)
targets={}
for row in (R/'receipts/Donors.tsv').read_text().splitlines():
 name,mode,blob,src,sha,n,deps=row.split('\t')
 if mode=='compile':
  b=(R/'donors'/(name+'.lean')).read_bytes()
  assert hashlib.sha256(b).hexdigest()==sha and len(b)==int(n)
  targets[name]=set(filter(None,deps.split(',')))
assert 0<len(targets)<=24
start=time.monotonic()
deadline=start+1200
def build(name):
 t=time.monotonic()
 args=['lean', ('-j4' if name=='IUPrintedDegreeLaws855Fused' else '-j2'),'-o','../objects/'+name+'.olean',name+'.lean']
 with (R/'logs'/(name+'.log')).open('w') as out:
  try:code=subprocess.run(args,cwd=R/'donors',stdout=out,stderr=subprocess.STDOUT,timeout=max(0,deadline-t)).returncode
  except subprocess.TimeoutExpired:code=124
 return code,time.monotonic()-t
done=set();running={}
log(f'Bounded donor build, {len(targets)} modules. Limit 1200 s. {time.strftime("%F %T UTC",time.gmtime())}')
with cf.ThreadPoolExecutor(max_workers=2) as pool:
 while targets or running:
  for n in list(targets):
   if len(running)>=2:break
   if targets[n]<=done:
    del targets[n]
    running[pool.submit(build,n)]=n
  assert running
  for job in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
   n=running.pop(job)
   code,dt=job.result()
   log(f'{time.monotonic()-start:7.2f}s  {n}  {dt:.2f}s  exit {code}')
   if code:sys.exit(code)
   done.add(n)
log('OK')

