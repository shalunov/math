import os,sys,re,json,csv,subprocess as sp,hashlib
from pathlib import Path as P
old=P('../iu322-ordinary')
d=os.environ['D']
def sha(s):return hashlib.sha256(s).hexdigest()
def git(*a):return sp.check_output(['git','-C','pins',*a])
def rows(path):return list(csv.DictReader(open(path),delimiter='\t'))
def check(pin,p,blob,h):
 assert 'IUR23' not in p and 'IU322FifteenRules' not in p
 b=git('rev-parse',pin+':'+p).decode().strip()
 assert b==blob,(p,b,blob)
 raw=git('show',pin+':'+p)
 assert sha(raw)==h,p
 return raw,re.findall(r'^(?:(?:public|meta|all) )*import ([\w.]+)',raw.decode(),re.M)
u=os.environ['U321'];v=os.environ['U311']
assert git('rev-parse','donor321').decode().strip()==u and git('rev-parse','donor311').decode().strip()==v
assert sha((old/'imports.tsv').read_bytes())=='d61656e1ea28d569782a5fc7345ce145fa9c7a50818c1ca9b4267284a12242b5'
assert git('show',u+':'+d+'/322-ordinary-internal-transport/imports.tsv')==(old/'imports.tsv').read_bytes()
roots=[P(x) for x in os.environ['LEAN_PATH'].split(':')]
data={}
for r in rows(old/'imports.tsv'):
 m=r['module'];p=r['source_path']
 if r['origin']=='target':p=d+'/322-ordinary-internal-transport/'+p
 raw,imps=check(u,p,r['git_blob'],r['source_sha256'])
 if r['origin']=='target':assert raw==(old/(m+'.lean')).read_bytes()
 assert ','.join(imps)==r['direct_source_imports'],m
 o=next(r/(m+'.olean') for r in roots if (r/(m+'.olean')).exists())
 assert sha(o.read_bytes())==r['olean_sha256'],m
 data[m]=[u,p,r['git_blob'],sha(raw),imps,r['olean_sha256']]
print('Confirmed',len(data),'preserved public source and object pairs',flush=True)
for f,rev,root in [('order321.tsv',u,'CECanonical321'),('order311.tsv',v,'IU311Whole')]:
 roster={r['module']:r for r in rows(f)}
 walked=set()
 def go(m):
  if m in walked:return
  if m not in roster:
   assert m in ('Lean','Init','Std') or m.startswith(('Lean.','Std.','Init.')),m
   return
  r=roster[m]
  b=r.get('git_blob',r.get('gitBlob'))
  h=r.get('source_sha256',r.get('sha256'))
  p=r['canonical_source_path'] if rev==u else (r['publicPath'] if r['publicPath']!='-' else d+'/311-whole/'+r['file'])
  raw,imps=check(rev,p,b,h)
  assert [x for x in imps if x!='Init']==[x for x in r['imports'].split(',') if x and x!='Init'],(m,imps,r['imports'])
  for i in imps:go(i)
  walked.add(m)
  if m in data:assert data[m][2:5]==[b,h,imps],m
  else:
   assert not any((r/(m+'.olean')).exists() for r in roots[1:]),m
   P('src',m+'.lean').write_bytes(raw)
   data[m]=[rev,p,b,h,imps,None]
 go(root)
 print(root,len(walked),'including shared imports. Omitted',sorted(roster.keys()-walked),flush=True)
assert data['CECanonical321'][2]=='a55e6849878e83620e444a7d712c7be06208a704'
assert data['IU311Whole'][2]=='f3008b079ef3e81e7b66bab75e7ea4962563f5ee'
assert git('rev-parse',u+':invariants-and-universality/Source/Canonical-Equivalences.tex').decode().strip()=='1d028a0c2a0ed9245c28009f3adf898ee71ba9a0'
print('Union',len(data),'missing',len(data)-165)
P('data.json').write_text(json.dumps(data,indent=1))
P('new.json').write_text(json.dumps({m:{'deps':r[4],'obj':r[5]} for m,r in data.items() if not r[5]}))
