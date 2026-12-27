"""Recheck only the eight client modules in a clean directory with exact public imports on LEAN_PATH."""
from pathlib import Path as P
import os,sys,subprocess as sp,csv,hashlib,shutil,re
root=P(__file__).resolve().parent
os.chdir(root)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
 b=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def imports(p):return re.findall(r'^import ([\w.]+)',p.read_text(),re.M)
dirs=[P(d) for d in os.environ['LEAN_PATH'].split(':') if d]
assert all(x.is_absolute() for x in dirs)
names=P('source-order.txt').read_text().splitlines()
assert len(names)==len(set(names))==8 and names[-1]=='C862Receiver'
assert not any((d/(n+'.olean')).exists() for d in dirs for n in names)
def check_inputs():
 seen=set()
 assert sha(P('imports.tsv'))=='c0e93bd5095f216591d54ea5988bc97cdcde92987de87227de4269ace5973fe3'
 for r in csv.DictReader(open('imports.tsv'),delimiter='\t'):
  m=r['module']
  assert all(x in seen or x=='Lean' or x.startswith('Mathlib.') for x in filter(bool,r['imports'].split(',')))
  found=[d/(m+'.olean') for d in dirs if (d/(m+'.olean')).exists()]
  assert len(found)==1 and sha(found[0])==r['olean_sha256'],(m,found)
  assert m not in seen
  seen.add(m)
 assert len(seen)==782
 print('BIND',len(seen),sha(P('imports.tsv')),flush=True)
 return seen
seen=check_inputs()
out=root/'checked'
out.mkdir()
lib=out/'obj';lib.mkdir()
logs=out/'logs';logs.mkdir()
env=dict(os.environ,LEAN_NUM_THREADS='2',LEAN_PATH=':'.join(map(str,[lib]+dirs)))
env.pop('LEAN_SRC_PATH',None)
def run(tag,args,cwd=root):
 print('RUN',tag,*args,flush=True)
 r=sp.run(args,cwd=cwd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT)
 p=logs/(tag+'.log')
 p.write_bytes(r.stdout)
 print('EXIT',tag,r.returncode,sha(p),flush=True)
 if r.returncode:print(r.stdout.decode()[:1000]);sys.exit(1)
 return r.stdout.decode()
for tool in ['lean','leanchecker']:print('TOOL',tool,sha(P(shutil.which(tool))))
v=run('version',['lean','--version'])
assert '4.35.0' in v and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v
opts=['--trust=0','-DwarningAsError=true','-DautoImplicit=false','-j2']
rows={};decl=set()
for i,m in enumerate(names,1):
 p=P('src',m+'.lean')
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|extern|implemented_by|native_decide)\b',p.read_text())
 deps=imports(p)
 assert set(deps)<=seen
 decl.update('IU862.Client.'+a for a in re.findall(r'^(?:def|theorem) (\w+)',p.read_text(),re.M))
 b=blob(p);h=sha(p)
 print('SOURCE',m,b,h,','.join(deps),flush=True)
 o=lib/(m+'.olean')
 r=run('build-'+m,['lean',*opts,'-o',str(o),p.name],root/'src')
 assert not r and sha(p)==h
 print('OBJECT',m,sha(o),flush=True)
 rows[m]=[str(i),m,str(p),b,h,sha(o),','.join(deps),sha(logs/('build-'+m+'.log'))]
 seen.add(m)
for m in names:
 r=run('kernel-'+m,['leanchecker','--verbose',m])
 assert r.strip()=='replaying '+m,r
 rows[m].append(sha(logs/('kernel-'+m+'.log')))
(out/'manifest.tsv').write_text('order\tmodule\tsource\tgit_blob\tsource_sha256\tolean_sha256\timports\tbuild_log_sha256\tkernel_log_sha256\n'+''.join('\t'.join(row)+'\n' for row in rows.values()))
ctrl=P('ClientAudit.lean')
print('CONTROLLER',ctrl,blob(ctrl),sha(ctrl),flush=True)
s=run('audit',['lean',*opts,ctrl.name])
assert not re.search('warning:|error:|sorryAx',s)
axnames=re.findall(r'^#print axioms (\S+)',ctrl.read_text(),re.M)
assert len(axnames)==len(set(axnames)) and decl<=set(axnames)
std={'propext','Classical.choice','Quot.sound'}
ax=[]
for n in axnames:
 a=re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s)
 assert a,n
 used=set(re.split(r',\s*',a[1].strip())) if a[1] else set()
 assert used<=std,(n,used)
 if n.endswith(('strict_predecessor_representation','one_sided_absorption_of_no_failureCode')):assert used==std
 ax.append(n+'\t'+','.join(sorted(used)))
(out/'axioms.tsv').write_text('name\taxioms\n'+'\n'.join(ax)+'\n')
for m,row in rows.items():
 assert sha(P(row[2]))==row[4] and sha(lib/(m+'.olean'))==row[5]
check_inputs()
print('PASS',len(names),'strict builds,',len(rows),'named replays,',len(decl),'client declarations,',len(ax),'axiom checks')
