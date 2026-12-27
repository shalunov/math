import json,csv,hashlib,subprocess as sp,os
from pathlib import Path as P
rec=P('receipts')
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def git(repo,*args):return sp.check_output(['git','-C',repo,*args]).decode().strip()
def rows(p):return list(csv.DictReader(open(p),delimiter='\t'))
pin=os.environ['U321'];whole=os.environ['U311']
D=os.environ['D']
assert pin=='082f722bd84b865e5b8c0d35954bdfde9fcadc5e' and whole=='41776896e71fedcda531005ac34bccfd65a515f4'
for f in ['Empty.lean','StrictReplay354.lean']:
 p='audit/'+f
 b=git('pins','rev-parse',pin+':'+D+'/322-ordinary-internal-transport/'+p)
 assert git('.','hash-object',p)==b
 print(p,b,sha(p))
print('Lean',sp.check_output(['lean','--version']).decode().strip())
assert sp.check_output(['lean','--githash']).decode().strip()=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
base=P('../iu-fifteen/mathlib')
for line in P('../iu322-ordinary/receipts/verification.log').read_text().splitlines()[-9:]:
 name,rev=line.split()
 root=base if name=='mathlib' else base/'.lake/packages'/name
 assert git(root,'rev-parse','HEAD')==rev and not git(root,'status','--porcelain','--untracked-files=no')
 print(name,rev)
print('Printed source',git('pins','rev-parse',pin+':invariants-and-universality/Source/Canonical-Equivalences.tex'))
data=json.load(open('data.json'))
roots=[P(x) for x in os.environ['LEAN_PATH'].split(':')]
dag={}
for m,v in data.items():dag[m]=v[4]
def closure(roster):
 s=set()
 def add(m):
  if m in s or m not in dag:return
  for n in dag[m]:add(n)
  s.add(m)
 for m in roster:add(m)
 return s
s=closure(['CECanonical321']);t=closure(['IU311Whole']);p=closure(['IU322Conditional'])
assert len(p)==165 and len(s)==149 and len(t)==144 and set(data)==s|t|p
print('Project closures, excluding stock and Mathlib')
print('IU322Conditional',len(p),'CECanonical321',len(s),'IU311Whole',len(t))
print('Shared producer imports',len(s&t),'all three',len(s&t&p),'union',len(data))
print('New objects',len((s|t)-p),'preserved',len(p))
for m in sorted((s|t)&p): print('Matched',m,data[m][2])
assert set(x.stem for x in P('build').glob('*.olean'))==set(data)-p
with open(rec/'inputs.tsv','w') as f:
 print('module','origin','revision','source_path','git_blob','source_sha256','olean_sha256','direct_source_imports',sep='\t',file=f)
 for m,(rev,path,b,h,deps,old) in data.items():
  o=next(r/(m+'.olean') for r in roots if (r/(m+'.olean')).exists())
  if old:assert sha(o)==old and m in p
  else:
   assert o.samefile(P('build',m+'.olean'))
   assert sha(P('src',m+'.lean'))==h
   assert (rec/(m+'.exit')).read_text().strip()=='0'
  print(m,'preserved' if old else 'built',rev,path,b,h,sha(o),','.join(deps),sep='\t',file=f)
print('Inputs checked',len(data),'inventory',sha(rec/'inputs.tsv'))
