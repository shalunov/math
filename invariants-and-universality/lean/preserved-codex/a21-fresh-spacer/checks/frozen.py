import hashlib, pathlib, os
P=pathlib.Path
os.chdir(P(__file__).resolve().parent.parent)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(p):
 b=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def check(path):
 out={}
 for l in path.read_text().splitlines():
  h,n=l.split('  ',1)
  p=path.parent/n
  assert sha(p)==h,n
  out[p]=h
 return out
a=P('../IUA21')
b=P('../Continuation')
assert sha(a/'source.sha256')=='631de1ecffe52a8cb3a728b56872c12f7b6812b223bc9a96ed5179ffa72ba09a'
assert sha(b/'source.sha256')=='62ed7e89c6104ae18afb70a2d0367528e9a65512178a819e68371d6dad4c332a'
pins=[]
for p in [a,b]:
 for n in ['source.sha256','receipts.sha256']:
  pins.append(p/n)
  check(p/n)
for name,g in [('IUDecoration','255e5863d6ce5918621d88cecdc1b3626dd346ba'),('IUInduction','17151283a694eb1308219a46b85ed2a461ef82bb'),('IUMatching','4c09b915a6e8c65f0c8349a991a822e3ea81578f')]:
 assert git(b/'src'/(name+'.lean'))==g,name
 print(name,g)
pins.extend([b/'objects.sha256',b/'pins.tsv',b/'providers.tsv',b/'modules-order'])
check(b/'objects.sha256')
for l in (a/'receipts/kernel.log').read_text().splitlines():
 if l.endswith('.olean') and '  ../verified/' in l:
  h,n=l.split('  ',1)
  assert sha(a/'receipts'/n)==h,n
  pins.append(a/'verified'/P(n).name)
assert sum(1 for p in pins if p.suffix=='.olean')==12
text=''.join(sha(p)+'  '+str(p)+'\n' for p in pins)
dest=P('frozen.sha256')
if dest.exists():assert dest.read_text()==text
else:dest.write_text(text)
print('PASS 12 smooth, 23 symbolic source and object identities. Frozen manifests',sha(dest))
