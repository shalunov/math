import subprocess,os,hashlib,csv,shutil,pathlib,concurrent.futures as cf,time,sys
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(name):return list(csv.DictReader(open('receipts/'+name+'.tsv'),delimiter='\t'))
rows=read('joint')
args=['lean','--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true','--root=providers']
src=Path('providers')
out=Path('lib')
log=Path('receipts/providers')
# Only the unaffected 911 providers, the original 921 chain and IU211Capture.
# The other 911 providers use their own original header and search path in lanes.py.
cat='IUBorelCategoryStock'
wide={cat}
for r in read('original911'):
 if set(r['direct_imports'].split(',')) & wide:wide.add(r['module'])
data={r['module']:r for r in rows if r['module'] not in (wide-{cat})}
assert len(data)==157
for d in (src,out,log,Path('out')): d.mkdir(exist_ok=True)
for k,r in data.items():
 p=Path('base',r['published_path'])
 q=src/(k+'.lean')
 if not q.exists():shutil.copyfile(p,q)
 assert sha(q)==sha(p)==r['sha256']
assert os.environ['LEAN_PATH']==str(Path('out').resolve())+':'+str(out.resolve())+':'+Path('receipts/stock-path').read_text().strip()
def task(m):
 p=src/(m+'.lean')
 o=out/(m+'.olean')
 c=args+['-o',str(o),str(p)]
 f=log/(m+'.log')
 (log/(m+'.cmd')).write_text(' '.join(c)+'\n')
 t=time.time()
 with f.open('w') as fd:
  r=subprocess.run(c,stdout=fd,stderr=subprocess.STDOUT)
 (log/(m+'.exit')).write_text(str(r.returncode)+'\n')
 if r.returncode:
  print('FAILED',m,r.returncode,f.read_text()[:900],flush=True)
 else:
  assert sha(p)==data[m]['sha256']
  (log/(m+'.sha')).write_text(sha(o)+'\n')
 print(m,r.returncode,round(time.time()-t,1),flush=True)
 return r.returncode
done=set()
for m in data:
 o=out/(m+'.olean')
 f=log/(m+'.sha')
 if o.exists() and f.exists() and f.read_text().strip()==sha(o):done.add(m)
pending=set(data)-done
deps={k:set(r['direct_imports'].split(','))&set(data) for k,r in data.items()}
failed=set()
jobs={}
depth={}
for m in reversed(data):depth[m]=1+max([depth[x] for x in depth if m in deps[x]]+[0])
with cf.ThreadPoolExecutor(max_workers=4) as pool:
 while pending or jobs:
  ready=sorted((k for k in pending if deps[k]<=done),key=lambda m:(-depth[m],m))
  for k in ready[:4-len(jobs)]:
   pending.remove(k)
   jobs[pool.submit(task,k)]=k
  if not jobs:break
  for job in cf.wait(jobs,return_when=cf.FIRST_COMPLETED).done:
   m=jobs.pop(job)
   if job.result():failed.add(m)
   else:done.add(m)
print('done',len(done),'failed',sorted(failed),'waiting',len(pending))
sys.exit(int(bool(failed or pending)))
