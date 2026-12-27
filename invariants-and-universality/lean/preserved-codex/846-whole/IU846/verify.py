from pathlib import Path
from datetime import datetime,timezone
import hashlib,subprocess,json,shlex,sys
now=lambda:datetime.now(timezone.utc).isoformat()
digest=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
flags=['--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
def run(log,args,inputs,artifacts=[]):
 with open(log,'a',encoding='utf-8') as f:
  print(now(),shlex.join(args),file=f)
  for p in inputs:print(digest(p),p,file=f)
  f.flush()
  result=subprocess.run(args,stdout=f,stderr=subprocess.STDOUT)
  print(now(),'exit',result.returncode,file=f)
  if result.returncode:raise RuntimeError(log)
  for p in artifacts:print(digest(p),p,file=f)
  print('',file=f)
print('environment',flush=True)
for name in ['strict','kernel','import','axioms','environment']:Path('evidence/'+name+'.log').write_text('')
run('evidence/environment.log',['lean','--version'],['order.txt','verify.py','audit/Declarations.json'])
for m in Path("order.txt").read_text().splitlines():
 p='work/'+m+'.lean';o='out/'+m+'.olean'
 print('strict',m,flush=True)
 run('evidence/strict.log',['lean',*flags,'-R','work','-o',o,p],[p],[o])
for m in Path("order.txt").read_text().splitlines():
 print('kernel',m,flush=True)
 run('evidence/kernel.log',['leanchecker','-v',m],['out/'+m+'.olean'])
for f,n in [('Types846','import'),('Axioms846','axioms')]:
 print(n,flush=True)
 p='audit/'+f+'.lean'
 run('evidence/'+n+'.log',['lean',*flags,'-R','audit',p],[p,'out/IU846Joint.olean'])
a=Path('evidence/axioms.log').read_text()
for _,k,d in json.load(open('audit/Declarations.json')):
 assert "'"+d+"'" in a,d
 if k=='theorem':
  line=next(l for l in a.splitlines() if "'"+d+"'" in l)
  assert 'depends on axioms:' in line or 'does not depend on any axioms' in line,line
import re
for ax in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',a):assert set(ax.split(', '))<={'Classical.choice','propext','Quot.sound'},ax
assert 'sorryAx' not in a
print('completed',flush=True)
