from pathlib import Path
import csv,os,hashlib,subprocess,concurrent.futures as cf,graphlib
os.chdir(Path(__file__).resolve().parent)
pin='c45afcbbe602389da18657f8195c7758edfd61d8'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
rows={r['module']:r for r in csv.DictReader(open('receipt/inputs.tsv'),delimiter='\t')}
def get(m):
 r=rows[m]
 p=Path('imports',m+'.lean')
 if m=='CanonicalEquivalences':p=Path('../src/CanonicalEquivalences.lean')
 if not p.exists():
  b=subprocess.run(['curl','-sfSL','--retry','2','--max-time','45','https://raw.githubusercontent.com/shalunov/math/'+pin+'/'+r['path']],capture_output=True)
  if b.returncode:print('get-failed',m,b.returncode,b.stderr.decode()[:100],flush=True);return False
  if hashlib.sha256(b.stdout).hexdigest()!=r['sha256']:print('mismatch',m,flush=True);return False
  p.write_bytes(b.stdout)
 b=p.read_bytes()
 assert sha(p)==r['sha256'] and hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==r['git_blob'],m
 return True
def compile_dep(m):
 if not requests[m].result():return False
 p=Path('build',m+'.olean')
 if m=='CanonicalEquivalences':p=Path('../build/CanonicalEquivalences.olean')
 if p.exists():print('existing',m,sha(p),flush=True);return True
 with Path('logs',m+'.log').open('w') as f:
  rc=subprocess.call(['lean','--trust=0','-j2','-o','../'+str(p),m+'.lean'],stdout=f,stderr=subprocess.STDOUT,cwd='imports')
 if rc:print('error',m,Path('logs',m+'.log').read_text()[:600],flush=True);return False
 print('built',m,sha(p),flush=True);return True
deps={n:[k for k in r['imports'].split(',') if k in rows] for n,r in rows.items()}
order=graphlib.TopologicalSorter(deps)
order.prepare()
with cf.ThreadPoolExecutor(6) as net,cf.ThreadPoolExecutor(3) as lean:
 requests={m:net.submit(get,m) for m in rows}
 active={}
 while order.is_active():
  active.update({lean.submit(compile_dep,m):m for m in order.get_ready()})
  if not active:break
  done,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
  for d in done:
   m=active.pop(d)
   if d.result():order.done(m)
print("total",sum(f.result() for f in requests.values()),len(list(Path('build').glob('*.olean'))),flush=True)
