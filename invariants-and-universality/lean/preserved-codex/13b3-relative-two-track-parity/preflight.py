import csv, hashlib, re, tarfile
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def read(p):return Path(p).read_bytes()
def digest(p):return sha(read(p))
def req(p,h):assert digest(p)==h,p
pins={
'../width/SHA256SUMS':'7cdadb04fb671b29f78599982bc3378fd32a77de3edc1fab86ee54b3470703bd',
'../width/evidence/strict.log':'8a0d469896aea563e3ff8ffbb26fa0550721a25ecfd1b504da40b0696d9025c0',
'../width/evidence/kernel.log':'fd0497e8294b39f06aed7389658ae6267fa7551a65f0c4282552f1d3fad3538e',
'../width/evidence/audit.log':'8a141191fb3f90782c2e29b9d90b8da50c7584ee07fb70a68d6f0cddcdb7c0f0',
'../width/evidence/ordered.tsv':'7b536b734cb2a7e50c125bc2dd79cc42179f40861619081023d5b97c8cc74d9f',
'../addresses/SHA256SUMS':'738b9555230d624fc23c594e72ca3a152d98c41e9d5e40dc44fae29b563772d3',
'../addresses/evidence/strict.log':'406f9b714141147fc2dd06316e71b644d55e67b385a7d2afbeda279692df5168',
'../addresses/evidence/kernel.log':'9b21db98a9cf8a6918ad019eea381a1110c7ee9993af1ebc19e3ff433eff21b6',
'../addresses/evidence/audit.log':'ee13e6936614213c2254ff865a7d8ce601c1ed4a0cd10c011561f389d307a170',
'../addresses/evidence/ordered.tsv':'916786d2b0db889474cdc87b159e1de7d283925d706a36dc9bde1d4474aa35a1',
'../multiplication/SHA256SUMS':'7ca0ed178b74b84d1c9a663eb0e7acd7620f676fb2a0530c69b745af122a367a',
'../multiplication/evidence/strict.log':'e2c9bdf65b7559f2103ea29b01e83458cbb9edb5976a4d5e9ee0976846fdf0f2',
'../multiplication/evidence/kernel.log':'145e920aa75bac91e7fff3a92959e1160d3944d14d06216161b1c5558af1a268',
'../multiplication/evidence/audit.log':'c496ab4265fb4e6f19b5bff1a14831925934d6470c54b994f07bfc76a14eed9b',
'../multiplication/evidence/ordered.tsv':'3509fa3cb886265442a385883e54225a316f78f53976ca9b641863f69036fe82',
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
rows=list(csv.DictReader(Path('../width/evidence/ordered.tsv').open(),delimiter='\t'))
assert len(rows)==17
mods=[]
for k,r in enumerate(rows):
 for t in ('source','object'):
  if not r[t].startswith('../'):r[t]='../width/'+r[t]
 src=read(r['source'])
 assert (len(src),sha(src),blob(src))==(int(r['bytes']),r['sha256'],r['git'])
 req(r['object'],r['object_sha256'])
 book=re.findall(r'^import (IU\w+)',src.decode(),re.M)
 assert ','.join(book)==r['book_imports'] and all(m in mods for m in book)
 if k>=7:assert book==[mods[-1]]
 mods.append(r['module'])
assert rows[-5]['git']=='440101361b7de704068381527d4a84de9ed3c7a2'
assert rows[-4]['git']=='10bc1246e9a8442ab2b6b3175fb143a99169f56d'
assert rows[-4]['sha256']=='d32d1c35eae1a1d878ee28b05d184334ce67bf8654bf6454bbb7c28206619b71'
assert rows[-4]['object_sha256']=='cb8e5b8ff3a5cf00626c04f11bb6e7cbdda4f66954cc24e62eabf3a831f239ad'
assert rows[-3]['git']=='9a085e1c0f1558822274c3e4857be58af946adff'
assert rows[-3]['sha256']=='b31a926051142436912027fb6d1332abea6091463629534dd9667ac14aa0a3a4'
assert rows[-3]['object_sha256']=='a2a8648a4ab8747d4b2114b9fdf7d4f4964a391d0202da3a2504798ad808e8d6'
assert rows[-2]['git']=='894a0a3ce09457eaa03964a2fce29b7deb19914e'
assert rows[-2]['sha256']=='e2a1a4f198312b6aacbd4867af07922694e12181efddf5edcc18e6ce93fb1c43'
assert rows[-2]['object_sha256']=='2a521a43f75f94b6f8c9769ce1eafcb06500da0a21972019776f6aa4d3d76b77'
assert rows[-1]['git']=='50ceefc7f885a9879023cd65e4a98c8597a5fc63'
assert rows[-1]['sha256']=='c099793998065a5df327cd75911b1054597ad2c8d4a8d9e90400815b60b57c77'
assert rows[-1]['object_sha256']=='62ad2563858cee9ad0053d1ff5b48faf2195f3a474129d7f3ac0e7d6e40ee6ad'
rows[-1]['origin']='shalunov/math@96f40bf0474f9db341a576d6939d36a461b0c2d8:invariants-and-universality/lean/preserved-codex/13b3-relative-single-track-width/src/IUActualRelativeTrackWidth.lean'
print('Verified 17 frozen sources and objects, eight original checkpoint indexes and arithmetic and track receipts')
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
for k in range(len(rows)):print(rows[k]['module'],rows[k]['git'],rows[k]['sha256'],rows[k]['object_sha256'])

