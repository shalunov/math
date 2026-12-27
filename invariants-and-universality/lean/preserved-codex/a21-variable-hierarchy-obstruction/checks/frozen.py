from pathlib import Path as P
from hashlib import sha256, sha1
from collections import Counter
import os,re
os.chdir(P(__file__).resolve().parents[2])
roots=dict(scheduled=P('Scheduled'),graded=P('Graded'),nested=P('Nested'),smooth=P('IUA21'),finite=P('Continuation'))
def hashfile(p):
 h=sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def manifest(p):
 for line in p.read_text().splitlines():
  h,n=line.split('  ',1)
  assert hashfile(p.parent/n)==h,(p,n)
for provider,h in [('scheduled','7136b899c955d0ebbae9a4f805c97164e1499e2aba199cc2b02adbd864c5961c'),('graded','1bf68b52beeb381733761038f6b6ccf477a4368c5be0a9df0709228c1ef8da57'),('nested','4e7be2ed6754c09b66e8f15d2aece25d1f08e4c8c25fd63eccc05e5e02720fb9'),('smooth','631de1ecffe52a8cb3a728b56872c12f7b6812b223bc9a96ed5179ffa72ba09a'),('finite','62ed7e89c6104ae18afb70a2d0367528e9a65512178a819e68371d6dad4c332a')]:
 root=roots[provider];sm=root/'source.sha256'
 assert hashfile(sm)==h
 if provider=='scheduled':assert hashfile(root/'SHA256SUMS')=='182cf9fa7790114357d7a1a83d01d7ed4e217bf5ac27d0cb6c976380155faf3e'
 if provider=='graded':assert hashfile(root/'SHA256SUMS')=='df980af73c17891d7839c773de116f60b4a1ee12278dabbbead82a2efe6a3878'
 if provider=='nested':assert hashfile(root/'SHA256SUMS')=='954539eba9f23a5253a2e330a8a425f42387aca15ddbf9262b3d0937cb17045e'
 for m in ['SHA256SUMS','source.sha256','receipts.sha256']:manifest(root/m)
 print('PASS retained source and receipt closure',provider,h)
ml=P('stock/mathlib')
assert ml.resolve().name=='mathlib4-56a005855ea17e0b0958f73ec801ae140b0a1679'
lean=P('stock/lean-4.35.0-linux')
def row(file):
 return [r.split('\t') for r in P('Scheduled',file).read_text().splitlines()[1:]]
src=row('providers.tsv');obj=row('provider-objects.tsv')
assert len(src)==4547 and len(obj)==13495
mods=[m for _,m,*_ in src]
assert mods==P('Scheduled/modules-order').read_text().splitlines()
assert len(set(mods))==len(mods) and mods[-1]=='SWScheduled'
counts=Counter()
seen=set()
for i,m,tag,name,h in src:
 if tag in roots:
  p=roots[tag]/'src'/name;counts[tag]+=1
  assert all(x in seen for x in re.findall(r'^import (\S+)',p.read_text(),re.M)),m
 elif tag=='Lean':p=lean/'src/lean'/name
 elif tag=='Mathlib':p=ml/name
 else:p=ml/'.lake/packages'/tag/name
 assert hashfile(p)==h,p
 seen.add(m)
assert counts==dict(scheduled=13,graded=12,nested=26,finite=10,smooth=12)
data=P('Nested/src/NTNNestedFamily.lean').read_bytes()
assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()=='2d0356ffe4fa155b80f2e693d1e4129961994563'
print('PASS ordered sources',len(src),counts,'including public 1202e0b7727c81a67ca4be2a1928f6b282210830 and e2b1da130e2b93a155780124c37f78d1544f482e')
for i,m,tag,name,size,h in obj:
 assert mods[int(i)-1]==m
 if tag in roots:p=roots[tag]/'verified'/name
 elif tag=='Lean':p=lean/'lib/lean'/name
 elif tag=='Mathlib':p=ml/'.lake/build/lib/lean'/name
 else:p=ml/'.lake/packages'/tag/'.lake/build/lib/lean'/name
 assert p.stat().st_size==int(size) and hashfile(p)==h,p
print('PASS original object hashes',len(obj),'parts, all 73 retained project providers and stock')
for mod,h in {'NTNEntries':'e226a13bc02be88b4489dd0c556053256d34c9a9','NTNBook':'a000f5dd8eab444f164c8aff0d1e8a950631bfa3','NTNParameters':'9ab08c055b94031d7734d1d7457bcdc8ab0d6a44','NTNScale':'16b0007afe944492e26139225b13890e71693ffd','NTNTransport':'a86ca4d820917165114d016efa30b91b6ef523e7','NTNQuotients':'5e0661cba422756615af26d7f72f5801c5eeeb73'}.items():
 b=P('Nested','src',mod+'.lean').read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
 print('PASS',mod,h)

for folder,mod,h in [('IUA21','IUPrewords','84a05eb699cbf3818448847101f4531564953616'),('Graded','GRPrefix','f4e768a55516abd6761631db146cfc62d404cab2'),('Graded','GRScale','9188a2a44ea8f787eedddbfd378148cd947c3294'),('Scheduled','SWScheduled','58c33f84c2beda4778b6266433c1df43717abe33'),('Graded','GRRoster','2ef12fe5c3304f5c4048d995874342570b89386f')]:
 b=P(folder,'src',mod+'.lean').read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
 print('PASS',mod,h)
