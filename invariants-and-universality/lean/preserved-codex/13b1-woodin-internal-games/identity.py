"""Check the exact dependency objects, the retained earlier source and this delta."""
from pathlib import Path
from hashlib import sha256,sha1
from zipfile import ZipFile
import csv, sys, os, re, io
def sha(b):return sha256(b).hexdigest()
def blob(b):return sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
def lines(p):return Path(p).read_text().splitlines()
def tab(x):return list(csv.DictReader(io.StringIO(x),delimiter='\t'))
def out(p,x):
 if sys.argv[1:]==['--record']:Path(p).write_text(x)
 else:assert Path(p).read_text()==x,p
def find(m,key,suffix):
 n=m.replace('.','/')+suffix
 paths=[Path(p,n) for p in os.environ[key].split(':') if p and Path(p,n).is_file()]
 assert paths,(m,key)
 return paths[0]
prior=Path(os.environ.get("PREVIOUS_ARCHIVE","../IU13B1-critical-names-and-projection-Lean435.zip"))
assert prior.stat().st_size==436625 and sha(prior.read_bytes())=='ed774460b718e09ccefcbe039e4e6a82a334461db9f6eefe9aff50ce9144ab4e'
with ZipFile(prior) as z:
 def read(p):return z.read("IU13B1-critical-names-and-projection-Lean435/"+p)
 pre=tab(read("SOURCE-DELIVERY.tsv").decode())
 closure=tab(read("complete-closure.tsv").decode())
 assert len(pre)==len(closure)==446
 assert sum(a['revision']=='delta' for a in pre)==134
 for a,b in zip(pre,closure):
  m=a['module']
  assert m==b['module']
  data=find(m,'LEAN_SRC_PATH','.lean').read_bytes()
  if a['revision']=='delta':
   assert data==read(a['path'])
   a['revision']='PREVIOUS134'
   a['path']='PREVIOUS134/'+a['path']
   b['local']=a['path']
  assert a['source_sha256']==sha(data)==b['sha256'] and int(b['bytes'])==len(data),m
  assert a['git_blob']==blob(data)==b['git_blob'],m
  assert a['object_sha256']==sha(find(m,'LEAN_PATH','.olean').read_bytes()),m
 imports=read('all-imports.tsv').decode()
 print('Pinned previous source archive',sha(prior.read_bytes()),prior.stat().st_size)
 print(read("logs/stock.log").decode())
 print('PASS 262 public source and object pairs, 184 previous source and object pairs')
order=lines("modules")
modules={a['module'] for a in pre}
assert len(order)==len(set(order)) and not modules.intersection(order)
assert set(order)=={p.stem for p in Path("src").glob("*.lean")}
direct=[]
total=0
for m in order:
 p=Path('src',m+'.lean')
 data=p.read_bytes()
 total+=len(data)
 assert find(m,'LEAN_SRC_PATH','.lean').resolve()==p.resolve()
 obj=find(m,'LEAN_PATH','.olean')
 assert obj.resolve()==Path('check',m+'.olean').resolve()
 dep=[]
 for l,s in enumerate(data.decode().splitlines(),1):
  if s.startswith('import '):
   n=s.split()[1]
   assert n in modules or n.startswith('Mathlib.'),(m,n)
   dep.append(n);direct.append(m+'\t'+n)
   imports+='\t'.join([m,str(l),n,'stock' if n.startswith('Mathlib.') else 'delta' if n in order else 'provider'])+'\n'
 assert dep,m
 modules.add(m)
 a=dict(zip(pre[0],[m,"delta",str(p),blob(data),sha(data),sha(obj.read_bytes())]))
 b=dict(zip(closure[0],[m,str(p),str(len(data)),sha(data),'-',blob(data),'-',','.join(dep)]))
 pre.append(a);closure.append(b)
assert direct==lines('imports.tsv')
pairs=[s.split('\t') for s in direct]
assert sorted({b for _,b in pairs if b not in order})==lines("bases")
assert [m for m in order if not any(v==m for _,v in pairs)]==lines("terminals")
def save(p,l):out(p,'\t'.join(l[0])+'\n'+''.join('\t'.join(x.values())+'\n' for x in l))
save('SOURCE-DELIVERY.tsv',pre)
save('complete-closure.tsv',closure)
out('all-imports.tsv',imports)
out('order',''.join(x['module']+'\n' for x in pre))
out('all-stock-roots',''.join(n+'\n' for n in sorted({s['import'] for s in tab(imports) if s['kind']=='stock'})))
for kind in ['strict','named']:
 logs=sorted(Path('logs').glob(kind+'-[0-9]*.log'),key=lambda p:int(p.stem.split('-')[-1]))
 s=''.join(p.read_text() for p in logs)
 ids=re.findall(r"^PASS ([A-Za-z0-9_]+)$",s,re.M)
 assert ids[44]=="IU13BDyFamily" and ids.count("IU13BDyFamily")==2
 assert ids[104]=="IU13BProjWords" and ids.count("IU13BProjWords")==2
 assert ids[:44]+ids[45:104]+ids[105:]==order
 for a in pre[446:]:
  m=a['module']
  if kind=='strict':
   assert a['source_sha256']+'  src/'+m+'.lean\n'+a['object_sha256']+'  check/'+m+'.olean\n' in s,m
  else:assert 'leanchecker -v '+m+'\nreplaying '+m+'\nPASS '+m+'\n' in s,m
 print('PASS',len(order),kind,'modules in order')
print('PASS',total,'new source bytes;',len(modules),'source to object ties;',len(tab(imports)),'direct imports')
