import os,sys,subprocess,hashlib,concurrent.futures
rows=[l.split('\t') for l in open('public/source-order.tsv').read().strip().splitlines()[1:-1]]
for n,p,b,h,d in rows:
 s=open(f'public/{n}.lean','rb').read()
 if hashlib.sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest()!=b:print("mismatch",n,flush=True);sys.exit(2)
jobs={}
def build(n,deps):
 for d in deps:
  if d in jobs: jobs[d].result()
 if os.path.exists('build/'+n+'.olean'):return
 with open('logs/'+n+'.log','w') as f:
  r=subprocess.run(['lean','--trust=0','-j1','-R','public','-o','build/'+n+'.olean','public/'+n+'.lean'],stdout=f,stderr=subprocess.STDOUT)
 if r.returncode:print("failed",n,flush=True);raise Exception(n)
 print("built",n,flush=True)
with concurrent.futures.ThreadPoolExecutor(4) as pool:
 for n,p,b,h,d in rows:jobs[n]=pool.submit(build,n,d.split(','))
 for k,v in jobs.items():v.result()
