#!/usr/bin/env python3
"""Check the nominal environment and fresh proof delta after verify.py."""
from pathlib import Path
import os, shlex, re, csv, sys, subprocess as sp,hashlib,concurrent.futures as cf

def check(b,m):
 if not b: raise ValueError(m)
def sha(p):
 return hashlib.sha256(p.read_bytes()).hexdigest()
def readtable(p):
 with open(p) as f: return list(csv.DictReader(f,delimiter='\t'))
def table(p,keys,records):
 with p.open('w') as f:
  out=csv.writer(f,delimiter='\t',lineterminator='\n')
  out.writerow(keys);out.writerows(records)
logs=Path('logs')
order=(logs/'order').read_text().splitlines()
pub={r['module']:r for r in readtable('audit/public.tsv')}
rx='IU931MeasureCategory'
sources={n:Path('project',('IU931IndependentTransfer' if n==rx else n)+'.lean') for n in order}
check(set(sources.values())==set(Path('project').glob('*.lean')) and len(order)==85,'project inventory')
mp=os.environ['MATHLIB_LEAN_PATH']
pp=os.environ.get('PUBLIC_PATH') or str(Path('public-build').resolve())
os.environ['LEAN_PATH']=mp+':'+pp+':'+str(Path('run').resolve())
flags='--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'.split()
def call(n):
 p=Path('audit',n+'.in')
 cwd='run' if n=='replay' else '.'
 args=['lean',*flags]+(['--run','/dev/stdin','../logs/roots','../logs/order'] if n=='replay' else ['--stdin'])
 with (logs/(n+'.log')).open('w') as f, p.open() as inp:
  print('LEAN_PATH='+os.environ['LEAN_PATH'],file=f)
  print(sha(p),p,file=f)
  print('cwd',cwd,'$',shlex.join(args),'<',('../' if cwd=='run' else '')+str(p),file=f,flush=True)
  r=sp.run(args,cwd=cwd,stdin=inp,stdout=f,stderr=sp.STDOUT)
  print('exit',r.returncode,file=f)
  print(n,r.returncode,flush=True)
  r.check_returncode()
def checklog(n):
 p=sources[n];o=Path('run',n+'.olean');l=logs/(n+'.log');t=l.read_text()
 check(t.endswith('success\n') and 'replaying '+n in t and 'exit 0\n' in t and
  t.count('exit 0\n')==4 and (' '.join(flags)) in t and sha(p) in t and sha(o) in t,n)
 return [n,p,sha(p),o,sha(o),l,sha(l)]
def modules(n):
 ans={}
 for line in (logs/(n+'.log')).read_text().splitlines():
  if line.startswith('OBJ '):
   _,name,o,*deps=line.split()
   check(name not in ans,'duplicate '+name)
   ans[name]=(Path(o),deps)
 return ans
def summary():
 allmods=modules('external')
 check(len(allmods)==5063 and not allmods.keys()&sources.keys(),'external modules')
 check([n for n in allmods if n in pub]==Path('setup/public-order').read_text().splitlines(),'public setup order')
 ep=modules('endpoint')
 check({n:v for n,v in ep.items() if n not in sources}==allmods,'outside imports changed')
 for n in order:
  o=Path('run',n+'.olean').resolve()
  deps=re.findall(r'^import (\S+)',sources[n].read_text(),re.M)
  if n in ep:
   check(ep[n][0]==o and [d for d in ep[n][1] if d!='Init']==deps,n+' mismatched resolution')
  else:
   print('Checked outside main import:',n)
  allmods[n]=(o,deps)
 check(len(allmods)==5148,'manifest size')
 seen=set();data=[]
 prefix=Path(sp.check_output(['lean','--print-prefix'],text=True).strip())/'lib/lean'
 for n,(o,deps) in allmods.items():
  check(set(deps)<=seen,n+str(set(deps)-seen))
  seen.add(n)
  h=sha(o)
  if n in pub:
   kind='public'
   if os.environ.get('PUBLIC_PATH'):check(h==pub[n]['object_sha256'],n+' wrong public object')
   check([d for d in deps if d!='Init']==re.findall(r'^(?:(?:public|meta|private) +)*import +(?:all +)?(\S+)',Path(pub[n]['path']).read_text(),re.M)+(['IUMarkedOrbitKechrisLouveauStock'] if n=='IUCountableNovikovJointTree' else []),n+' header')
  elif n in sources:kind='project'
  else:
   kind='stock'
   check(o.is_relative_to(prefix) or any(o.is_relative_to(x) for x in mp.split(':')),o)
  data.append([n,kind,'yes' if n in ep else 'no',o,h,' '.join(d for d in deps if d!='Init')])
 table(logs/'objects.tsv',['module','kind','from_IU931Printed','path','sha256','imports_except_Init'],data)
 print('outside',len(allmods)-len(sources),'public',len(pub),'project',len(sources),'combined',len(data),'via IU931Printed',len(ep))
 r=(logs/'replay.log').read_text()
 nom=(logs/'nominal.log').read_text()
 a=re.search(r'85 modules\s+(\d+) constants\s+(\d+) theorem entries\s+skipped 0\s+project axioms 0',r)
 b=re.search(r'AUDITED (\d+) declarations including (\d+) theorem entries',nom)
 check(a and b and a.groups()==b.groups(),'kernel and signature totals')
 print(a.group(0),b.group(0),sep='\n')
 print('endpoint, axiom, object and replay checks OK')
if __name__=='__main__':
 if sys.argv[1:]:
  for n in sys.argv[1:]:call(n)
 else:
  table(logs/'project.tsv',['module','source','source_sha256','object','object_sha256','receipt','receipt_sha256'],map(checklog,order))
  with cf.ThreadPoolExecutor(max_workers=3) as pool:
   list(pool.map(call,['replay','nominal','endpoint','independent','external']))
  summary()
