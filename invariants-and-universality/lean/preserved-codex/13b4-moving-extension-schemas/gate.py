from pathlib import Path
import csv,hashlib,re,json,os
def stats(f):
 b=Path(f).read_bytes()
 return len(b),hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),hashlib.sha256(b).hexdigest()
S=json.loads(Path('../joined/PUBLIC-PROVIDERS.json').read_text())
R=S['provider_order']
seen=set()
paths=[Path(i) for i in os.environ['LEAN_PATH'].split(':')]
pin=[s.split('\t') for s in Path('tail-pins.tsv').read_text().splitlines()]
order=list(csv.DictReader(open('tail-order.tsv'),delimiter='\t'))
assert len(pin)==len(order)==24
for idx,((m,ref,path,blob,sha,ob),r) in enumerate(zip(pin,order)):
 assert (m,blob,sha,ob)==(r['module'],r['git'],r['sha256'],r['object_sha256'])
 if idx<13:
  p=R[idx]
  assert (m,path,blob,sha,ob)==tuple(p[k] for k in ['module','path','git_blob','sha256','original_olean_sha256']),m
  imports=p['imports']
 else:
  f=Path('providers',m+'.lean')
  assert stats(f)==(int(r['bytes']),blob,sha),(m,stats(f),r)
  imports=re.findall(r'^import (\S+)',f.read_text(),re.M)
 assert ','.join(x for x in imports if x.startswith('IU'))==r['book_imports'],m
 assert (set(imports)-set(S['mathlib']['direct_imports']))<=seen
 assert m not in seen
 seen.add(m)
 print(idx+1,m,blob,sha)
for p in R+ [dict(module='IUActualIndiscernibleClubTheoryResolved',local_olean_sha256='0bdb91e79b91c71ecf2c5e8ff063651246f0a187ef5b75697a435a651cd3cf81')]:
 f=[q/(p['module']+'.olean') for q in paths if (q/(p['module']+'.olean')).exists()]
 assert len(f)==1 and stats(f[0])[2]==p['local_olean_sha256']
assert stats('../joined/IUActualIndiscernibleClubTheoryResolved.lean')==(5641,'a9e2f0ff48f47e132d88f2055cba972ce4b2d44a','e4328b5155c14bac3785949ac9285a85417b39f6c68e5bb3ddb289cc3996b601')
print('Public source pins verified. All shared objects and the original local sibling match.')
