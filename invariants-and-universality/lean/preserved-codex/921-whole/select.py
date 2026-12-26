import csv, subprocess, re, hashlib
from pathlib import Path
from collections import OrderedDict
pr=Path('base')
out=Path('receipts')
prefix='invariants-and-universality/lean/preserved-codex/'
def read(name):
 return list(csv.reader((pr/prefix/name).read_text().splitlines(),delimiter='\t'))[1:]
def git(*args):return subprocess.check_output(['git','-C',str(pr),*args],text=True).strip()
assert git('rev-parse','HEAD')=='6942d50582e4eff0cf241a90741c523e02d4bcdc'
assert not git('status','--porcelain')
for rev in ['HEAD','6fcbf322f7427c66d562949b1380a8b2cf5c36c9']:
 assert git('rev-parse',rev+':invariants-and-universality/Source/InvariantChoice.tex')=='2cc034353cd9a50c6549fd7924becdadce71f143'
def spec(k,p,b,s='-',i='-'):
 f=pr/p
 if f.stem!=k:print("manifest logical path",k,p)
 a=f.read_bytes()
 assert git('hash-object',p)==b,(k,p,b)
 h=hashlib.sha256(a).hexdigest()
 assert s in ('-',h),(p,s,h)
 t=a.decode()
 imps=re.findall(r'^(?:public |private )?import\s+([\w.]+)',t,re.M)
 if i!='-':assert set(imps)==set(i.split(',')),(p,imps,i)
 ns=','.join(dict.fromkeys(re.findall(r'^namespace ([\w.]+)',t,re.M)))
 return (k,p,b,h,','.join(imps),ns)
def write(name,rows):
 with open(out/(name+'.tsv'),'w') as f:
  print('module','published_path','git_blob','sha256','direct_imports','namespaces',sep='\t',file=f)
  for r in rows:print(*r,sep='\t',file=f)
def deps(d,k):return [n for n in d[k][4].split(',') if n and not n.startswith(('Mathlib','Lean','Std','Batteries','Aesop','Qq','Init','Plausible','ProofWidgets'))]
def collect(d,keys):
 ans={}
 def take(k):
  if k in ans:return
  for p in deps(d,k):take(p)
  ans[k]=d[k]
 for k in keys:take(k)
 return {k:r for k,r in d.items() if k in ans}
D={}
for r in read('911/source-order.tsv'):
 k=r[0]
 D[k]=spec(*r)
 if k=='IU911Pullback':break
A=collect(D,['IU911Pullback'])
print('911 closure',len(A),'from',len(D),'dropped',set(D)-set(A))
write('original911',A.values())
B={}
for _,k,p,nb,b,h,i in read('921-scoped/receipts/closure.tsv'):
 B[k]=spec(k,p,b,h,i)
assert len(B)==21
for k,h in [('IU921CategorySplice','7f95249889d3278a12f34abe30ed14567bf53626ed1eaadc6ab40e5370d31163'),('IU921HaarWholeField','99f523a6ff4842c76643dce6720e6389373db3c19aaf0782af746aa27bdac36f')]:
 p=prefix+'921-scoped/src/'+k+'.lean'
 B[k]=spec(k,p,git('rev-parse','HEAD:'+p),h,'IU211Actions')
s=read('921-scoped/receipts/sources.tsv')
assert len(s)==20
for r,r2 in zip(s,read('921-scoped/receipts/modules.tsv'),strict=True):
 k,nb,b,h=r
 assert r==r2[:4] and r2[-2:]==['0','0']
 B[k]=spec(k,prefix+'921-scoped/src/'+k+'.lean',b,h,r2[6])
print('921 closure',len(collect(B,['IU921TypicalConstantSelection'])),'full order',len(B))
write('original921',B.values())
_,k,p,nb,b,h,i=next(r for r in read('211/source-order.tsv') if r[1]=='IU211Capture')
B[k]=spec(k,p,b,h,i)
for k in A.keys()&B.keys():
 print('overlap',k,A[k][2],B[k][2])
 if A[k]!=B[k]:
  assert k=='IUBorelCategoryStock'
  p,q=[(pr/d[k][1]).read_bytes() for d in (A,B)]
  assert p[p.index(b'namespace '):]==q[q.index(b'namespace '):]
  print('identical body starting at namespace',hashlib.sha256(p[p.index(b'namespace '):]).hexdigest())
d=A|B
C=collect(d,['IU911Pullback','IU211Capture','IU921TreeValidation'])
print('joint',len(C),'removed by narrowing',set(A)-set(C))
for k,r in C.items():
 if 'IUBorelCategoryStock' in deps(C,k):print('category imported by',k)
for k,r in C.items():
 for p in deps(C,k):assert list(C).index(p)<list(C).index(k),(k,p)
write('joint',C.values())
write('receiver',collect(C,['IU911Pullback','IU211Capture','IU921TypicalConstantSelection']).values())
(out/'mathlib.txt').write_text('\n'.join(sorted({p for r in D.values() for p in r[4].split(',') if p.startswith('Mathlib.')} | {p for r in B.values() for p in r[4].split(',') if p.startswith('Mathlib.')}))+'\n')
