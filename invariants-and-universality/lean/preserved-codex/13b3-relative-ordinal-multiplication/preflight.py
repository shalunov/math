import csv, hashlib, re, tarfile
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def read(p):return Path(p).read_bytes()
def digest(p):return sha(read(p))
def req(p,h):assert digest(p)==h,p
pins={
'../SHA256SUMS':'ebe474d75ae843b9c22e5475d09d160b0daf98fd6e448d25a43ede5883a140db',
'../inside/SHA256SUMS':'670ae09b2431f09f864ec06b8e0d475d98a787b258633fabaffdd114430aeb2f',
'../history/SHA256SUMS':'0eca7f09b3525d56871326addaf654748c0c4d5ab867cec42cbf67b7b8814d83',
'../orders/SHA256SUMS':'b0069d726e6eb49339ca3bfbbe0705080d666fb8311bd58b7446520feb8e4fd8',
'../addition/SHA256SUMS':'f43a21091e54b7ec74ac3cade7155bedee2729d5dfdc678709ef89b53c262f88',
'../addition/evidence/ordered.tsv':'1dd2666f385383f2e7ffbf44f2294faf1aec89bf361b0cedac8b8fa86ae42de3',
'../addition/evidence/strict.log':'064e67ffa1335ab44eae2ece0301b313cf9cdc19e01743ab0fcd5b7070aed664',
'../addition/evidence/kernel.log':'e8ccadf96dcffc00c91427a48015a8fbca2a1c94a1095db69d811380f04ee4cc',
'../addition/evidence/audit.log':'a505db3310e32b8ca01d9532de2347406d93f6fce8ed022cd8434ebd7f2bcee6'}
for p,h in pins.items():
 req(p,h)
 if p.endswith('SHA256SUMS'):
  for line in read(p).decode().splitlines():
   v,f=line.split('  ',1)
   req(Path(p).parent/f,v)
rows=list(csv.DictReader(Path('../addition/evidence/ordered.tsv').open(),delimiter='\t'))
assert len(rows)==14
mods=[]
for k,r in enumerate(rows):
 for t in ('source','object'):
  if not r[t].startswith('../'):r[t]='../addition/'+r[t]
 src=read(r['source'])
 assert (len(src),sha(src),blob(src))==(int(r['bytes']),r['sha256'],r['git'])
 req(r['object'],r['object_sha256'])
 book=re.findall(r'^import (IU\w+)',src.decode(),re.M)
 assert ','.join(book)==r['book_imports'] and all(m in mods for m in book)
 if k>=7:assert book==[mods[-1]]
 mods.append(r['module'])
assert rows[-2]['git']=='440101361b7de704068381527d4a84de9ed3c7a2'
assert rows[-1]['git']=='10bc1246e9a8442ab2b6b3175fb143a99169f56d'
assert rows[-1]['sha256']=='d32d1c35eae1a1d878ee28b05d184334ce67bf8654bf6454bbb7c28206619b71'
assert rows[-1]['object_sha256']=='cb8e5b8ff3a5cf00626c04f11bb6e7cbdda4f66954cc24e62eabf3a831f239ad'
rows[-1]['origin']='shalunov/math@767683409ca31790251085fee435ed1f439578a3:invariants-and-universality/lean/preserved-codex/13b3-relative-ordinal-addition/src/IUActualRelativeOrdinalAddition.lean'
print('Verified 14 prior sources and objects, five original checkpoint indexes and pinned addition receipts')
math='56a005855ea17e0b0958f73ec801ae140b0a1679'
with tarfile.open('original-workspace/proof/mathlib.tar.gz') as t:
 top=t.next().name
 assert top=='mathlib4-'+math
 print('Mathlib archive',top)
 name='Mathlib/SetTheory/Ordinal/Arithmetic.lean'
 data=read('original-workspace/proof/mathlib/'+name)
 assert t.extractfile(top+'/'+name).read()==data
 print(name,blob(data),sha(data))
assert read('original-workspace/proof/mathlib/lean-toolchain').decode().strip()=='leanprover/lean4:v4.35.0'
for k in (4,6,7,12,13):print(rows[k]['module'],rows[k]['git'],rows[k]['sha256'],rows[k]['object_sha256'])

