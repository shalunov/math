from pathlib import Path as P
import hashlib,csv,subprocess,json,re
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(b):return hashlib.sha1(b"blob %d\0"%len(b)+b).hexdigest()
def rows(f):return list(csv.DictReader(P(f).read_text().splitlines(),delimiter='\t'))
def exact(p,b):
 if p.exists(): assert p.read_bytes()==b,p
 else: p.write_bytes(b)
for f,(g,s) in json.loads(P('material.json').read_text()).items():
 b=s.encode()
 assert git(b)==g
 exact(P('lib' if f.endswith('.lean') else 'pins')/f,b)
ds=rows('pins/modules.tsv')[:113]
ps=rows('../joined223/donor/PORTABLE-SOURCE-ORDER.tsv')[:112]
assert len(ds)==113 and len(ps)==112
for i,d in enumerate(ds):
 m=d['module']
 if i<112:
  assert all(d[k]==ps[i][k] for k in ['module','git_blob','sha256','object_sha256']),(m,ps[i]['module'])
 p=P('../fo223/lib' if i<51 else '../joined223/lib' if i<104 else '../joined223/donor' if i<112 else 'lib')/(m+'.lean')
 assert sha(p)==d['sha256'] and p.stat().st_size==int(d['bytes']) and git(p.read_bytes())==d['git_blob'],p
 imp=re.findall(r'^import (\w+)$',p.read_text(),re.M)
 assert ','.join(imp)==d['direct_imports'],(m,imp,d['direct_imports'])
 if i<104:assert sha(p.with_suffix('.olean'))==d['object_sha256'],m
 elif i<112:exact(P('lib')/p.name,p.read_bytes())
print('112 old pins and exact zero-one source, imports and retained 104 object hashes verified',flush=True)
for d in ds[104:]:
 m=d['module']
 p=P('lib')/(m+'.olean')
 if not p.exists():
  with open('logs/'+m+'.import','x') as f:
   cmd=['lean','-t0','-DautoImplicit=false','-DwarningAsError=true','-o',m+'.olean',m+'.lean']
   print(sha(p.with_suffix('.lean')),m+'.lean',file=f)
   print(*cmd,file=f,flush=True)
   subprocess.run(cmd,cwd='lib',stdout=f,stderr=subprocess.STDOUT,check=True)
   print(sha(p),p.name,file=f)
 assert sha(p)==d['object_sha256'],(m,sha(p),d['object_sha256'])
 print(m,'object exact',flush=True)
src=P('../joined223/join/J223Internal.lean')
assert sha(src)=='05833ae1bfac1cb9a744d6fd89bb01f3453092e0cda3653567672cab43dc3396'
exact(P('src/J223Internal.lean'),src.read_bytes())
