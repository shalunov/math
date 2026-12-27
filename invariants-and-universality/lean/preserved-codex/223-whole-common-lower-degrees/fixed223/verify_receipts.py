from pathlib import Path as P
import csv,hashlib,re
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
def read(p):return list(csv.DictReader(open(p),delimiter='\t'))
def write(p,rows):
 with open(p,'w') as f:
  w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n')
  w.writeheader()
  w.writerows(rows)
old=P('../actual223')
assert sha((old/'SHA256SUMS').read_bytes())=='c7400fe2a629135d655482422fecb4a7d2101b819832f90e63964373753d57bd'
assert sha((old/'SOURCE-ORDER.tsv').read_bytes())=='eae9285b9be97a901abb731454bc9572e9440db57a5ef8d0ad12ea0420bad520'
previous=P('../projection223')
assert sha((previous/'SHA256SUMS').read_bytes())=='e87ba4311e0ec734ea6b5fda9654573bd9150658395d5248898126d107a5ab3b'
assert sha((previous/'SOURCE-ORDER.tsv').read_bytes())=='d0ee7466b61656f4accc10f7fbc6ed211a2eb5911848f2b627c1a50eed6ecf54'
assert sha(P('UPSTREAM.tsv').read_bytes())=='95bcafd97548b0387e303d4c335d9aca58cca3c7802122feffba97f9b1377950'
pin='67bc5700a9a375e247133d12fcd2e2124d94feed'
prior='b6f37e159e6e6dbe67f6b6326e6ab15da8e88422f3ae222b273f29e7b331f157'
memo={i['module']:i for i in read(old/'SOURCE-ORDER.tsv')}
snap={i['module']:i for i in read(previous/'PUBLIC-BLOBS.tsv')}
rows={};receipts=[];aud=[]
def register(n,role,ref,path,p,q):
 b=p.read_bytes();a=q.read_bytes()
 imp=re.findall(r'^import\s+(\w+)',b.decode(),re.M)
 assert n not in rows and q.name==n+'.olean' and p.name==n+'.lean' and all(k in rows or k=='Lean' for k in imp),n
 rows[n]=dict(module=n,role=role,ref=ref,path=path,bytes=len(b),git_blob=blob(b),sha256=sha(b),imports=','.join(imp),object_bytes=len(a),object_sha256=sha(a))
 return rows[n]
for o in read(previous/'SOURCE-ORDER.tsv'):
 n=o['module']
 if o['role']=='audit': continue
 if o['role']=='public':
  for k in 'ref path git_blob bytes'.split(): assert snap[n][k]==o[k],(n,k)
  r=register(n,'public',o['ref'],o['path'],old/memo[n]['local_source'],old/memo[n]['local_object'])
 else:
  p=previous/o['path']
  r=register(n,'retained',prior,o['path'],p,p.with_suffix('.olean'))
 for field in ['git_blob','sha256','object_sha256','imports','bytes','object_bytes']:assert str(r[field])==o[field],(n,field)
shared=0;missing=0
for u in read('UPSTREAM.tsv'):
 n=u['module']
 if u['kind']=='audit':continue
 if n in rows:
  shared+=1
  r=rows[n]
 else:
  missing+=1
  p=P('lib',n+'.lean')
  f=pin if u['commit']=='-' else u['commit']
  path=u['repository_path'] if u['repository_path']!='-' else 'invariants-and-universality/lean/preserved-codex/222-internal-support-or-residue/'+p.name
  r=register(n,'public',f,path,p,p.with_suffix('.olean'))
 for field in ['git_blob','sha256','object_sha256','bytes']:assert str(r[field])==u[field],(n,field)
 assert r['imports']==u['direct_imports'],(n,r['imports'],u['direct_imports'])
print('Matched public §222 inputs:',shared,'retained,',missing,'additional')
proofs=P('order.txt').read_text().split()
clients=['F223DecoderAudit','F223Audit','F223PublicAudit','F223FinalAudit']
for n in proofs+clients:
 p=P('src',n+'.lean');q=p.with_suffix('.olean')
 r=register(n,'audit' if n in clients else 'proof','delta',str(p),p,q)
 assert not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide)\b',p.read_text())
 st=P('receipts',n+'.strict');ker=P('receipts',n+'.kernel')
 u=st.read_text();v=ker.read_text()
 assert '+ lean -j3 -t0 -DwarningAsError=true -DautoImplicit=false -o '+n+'.olean '+n+'.lean\n' in u
 assert '4.35.0' in u and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in u
 assert r['git_blob'] in u and '\nstrict compiler exit 0\n' in u
 assert '+ leanchecker -v '+n+'\n' in v and '\nreplaying '+n+'\n' in v and '\nnamed kernel exit 0\n' in v
 for log in u,v:
  assert r['sha256']+'  '+p.name in log and r['object_sha256']+'  '+q.name in log
  assert not re.search(r': (warning|error):|sorryAx',log)
 receipts.append(dict(module=n,sha256=r['sha256'],object_sha256=r['object_sha256'],strict=str(st),strict_sha256=sha(st.read_bytes()),kernel=str(ker),kernel_sha256=sha(ker.read_bytes())))
 if n in clients:
  ax=read(n+'-declarations.tsv')
  lines=u.splitlines()
  for declaration in ax:
   k=declaration['declaration']
   a=[(i+1,line) for i,line in enumerate(lines) if line.startswith("'"+k+"' ")]
   assert len(a)==1,(k,a)
   line,z=a[0]
   assert z.split("' ")[1] in ['depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]','does not depend on any axioms'],z
   aud.append(dict(client=n,**declaration,receipt=str(st),line=line,result=z.split("' ")[1]))
  print(n,len(ax),'total audit entries',sum(i['role']=='theorem' for i in ax),'theorems',sum(i['role']=='def' for i in ax),'definitions')
def closure(to):
 seen=set()
 def add(n):
  if n in seen or n in ('Lean',''):return
  seen.add(n)
  for k in rows[n]['imports'].split(','):add(k)
 for t in to:add(t)
 return [r for k,r in rows.items()if k in seen]
for title,nn in [('DECODER-ORDER',[clients[0]]),('PUBLIC-ORDER',[clients[0],clients[2]]),('SOURCE-ORDER',clients)]:
 cc=closure(nn);write(title+'.tsv',cc)
 print(title,len(cc),'public',sum(r['role']=='public' for r in cc),'proofs',sum(r['role']=='proof' for r in cc))
assert set(proofs)<=set(r['module'] for r in closure(['F223Final']))
assert not any(z['role']=='retained' for z in closure(['F223Unlisted']))
assert len(closure(['F223Final']))==len(rows)-len(clients)
write('RECEIPTS.tsv',receipts)
write('AXIOMS.tsv',aud)
print('source and object hashes, direct imports, local retained pins, strict and kernel receipts and all four fresh client outputs matched')
