import hashlib, re, csv, json, tarfile
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def read(p):return Path(p).read_bytes()
def digest(p):return sha(read(p))
def req(p,h):assert digest(p)==h,p
pins={'../SHA256SUMS':'ebe474d75ae843b9c22e5475d09d160b0daf98fd6e448d25a43ede5883a140db','../inside/SHA256SUMS':'670ae09b2431f09f864ec06b8e0d475d98a787b258633fabaffdd114430aeb2f','../history/SHA256SUMS':'0eca7f09b3525d56871326addaf654748c0c4d5ab867cec42cbf67b7b8814d83','../orders/SHA256SUMS':'b0069d726e6eb49339ca3bfbbe0705080d666fb8311bd58b7446520feb8e4fd8','../orders/evidence/ordered.tsv':'5c411689341e2a0af69f5985b13b875af355f0f75eff104e7d872c929f9fd5db','../orders/evidence/receipts.tsv':'0e10098e98611a1bbef4a284ad8c91463eecece8c7504bd597abba6a6e7be9d1'}
for p,h in pins.items():req(p,h)
rows=list(csv.DictReader(Path('../orders/evidence/ordered.tsv').open(),delimiter='\t'))
assert len(rows)==13
mods=[]
for k,r in enumerate(rows):
 for t in ('source','object'):
  if not r[t].startswith('../'):r[t]='../orders/'+r[t]
 src=read(r['source'])
 assert (len(src),sha(src),blob(src))==(int(r['bytes']),r['sha256'],r['git'])
 req(r['object'],r['object_sha256'])
 book=re.findall(r'^import (IU\w+)',src.decode(),re.M)
 assert ','.join(book)==r['book_imports'] and all(m in mods for m in book)
 if k>=7:assert book==[mods[-1]]
 mods.append(r['module'])
 if k==4:r['origin']='shalunov/math@bfc144638a0eadf2e2deeb583d5885e1dcbe5ed0:invariants-and-universality/lean/preserved-codex/13b3-relative-level-schemas/src/IUActualRelativeLevelSchemas.lean'
 if k==7:r['origin']='shalunov/math@9ebc62255c7a109d890869daf6647680d58971f2:invariants-and-universality/lean/preserved-codex/13b3-bounded-relative-history/src/IUActualRelativeBoundedHistory.lean'
 if k>=8:r['origin']='retained@01a2b57b-d582-70d1-999d-3c091ef87459'
assert rows[-1]['git']=='440101361b7de704068381527d4a84de9ed3c7a2' and rows[-1]['object_sha256']=='ef10e8bd7938e1b9c41a5b5dc71fc98b70629ecac82cf209deed05556f1f36bb'
print('All 13 pinned provider files and objects verified, six original manifests intact')
math='56a005855ea17e0b0958f73ec801ae140b0a1679'
with tarfile.open('original-workspace/proof/mathlib.tar.gz') as t:
 top=t.next().name
 print('Mathlib archive root',top)
 assert math in top
assert read('original-workspace/proof/mathlib/lean-toolchain').decode().strip()=='leanprover/lean4:v4.35.0'
for k in (4,6,7,12):print(rows[k]['module'],rows[k]['git'],rows[k]['sha256'],rows[k]['object_sha256'])
