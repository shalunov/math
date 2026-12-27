"""Check the new delta against already compiled imports. See README.md."""
from pathlib import Path as P
import sys,os,csv,subprocess as sp,hashlib,re,shutil
root=P(__file__).resolve().parent
os.chdir(root)
stage=sys.argv[1]
assert stage in ['sampler','join']
out=root/(stage+'-checks')
out.mkdir()
obj=out/'obj'
obj.mkdir()
logs=out/'logs'
logs.mkdir()
dirs=[P(t) for t in os.environ['LEAN_PATH'].split(':')]
if stage=='join':dirs.insert(0,root/'sampler-checks/obj')
assert all(t.is_absolute() for t in dirs)
env=dict(os.environ,LEAN_NUM_THREADS='2',LEAN_PATH=':'.join(map(str,[obj]+dirs)))
env.pop('LEAN_SRC_PATH',None)
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def run(tag,cmd,cwd=root):
 print('RUN',tag,*cmd,flush=True)
 r=sp.run(cmd,cwd=cwd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT)
 path=logs/(tag+'.log')
 path.write_bytes(r.stdout)
 print('EXIT',tag,r.returncode,sha(path),flush=True)
 if r.returncode:print(r.stdout.decode()[:1500]);sys.exit(1)
 return r.stdout.decode()
def require(m):
 files=[d/(m+'.olean') for d in dirs if (d/(m+'.olean')).exists()]
 assert len(files)==1,(m,files)
 print('INPUT',m,sha(files[0]),flush=True)
for n in ['lean','leanchecker']:print('TOOL',n,sha(shutil.which(n)))
v=run('version',['lean','--version'])
assert '4.35.0' in v and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v
order=P(stage+'-order.txt').read_text().splitlines()
assert len(set(order))==len(order)
opts=['--trust=0','-DwarningAsError=true','-DautoImplicit=false','-j2']
rows={}
for m in order:
 p=P('src',m+'.lean')
 b=p.read_text()
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|extern|implemented_by|native_decide)\b',b)
 deps=re.findall(r'^import (\w+)',b,re.M)
 for n in deps:
  if n not in rows:require(n)
 h=sha(p)
 print('SOURCE',m,h,','.join(deps),flush=True)
 o=obj/(m+'.olean')
 s=run('build-'+m,['lean',*opts,'-o',str(o),p.name],root/'src')
 assert s=='' and sha(p)==h
 print('OBJECT',m,sha(o),flush=True)
 rows[m]=[m,str(p),h,sha(o),','.join(deps),sha(logs/('build-'+m+'.log'))]
for m in order:
 s=run('kernel-'+m,['leanchecker','--verbose',m])
 assert s.strip()=='replaying '+m,s
 rows[m].append(sha(logs/('kernel-'+m+'.log')))
(out/'manifest.tsv').write_text('module\tsource\tsource_sha256\tolean_sha256\timports\tbuild_log_sha256\tkernel_log_sha256\n'+'\n'.join('\t'.join(x) for x in rows.values())+'\n')
ctrl=P(stage.capitalize()+'Audit.lean')
print('CONTROL',ctrl,sha(ctrl),flush=True)
s=run('audit',['lean',*opts,ctrl.name])
assert not re.search('warning:|error:|sorryAx',s)
names=re.findall(r'^#print axioms (\S+)',ctrl.read_text(),re.M)
assert len(names)==len(set(names))
std={'propext','Classical.choice','Quot.sound'}
ax=[]
for n in names:
 m=re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s)
 assert m,n
 used=set(re.split(r',\s*',m[1].strip())) if m[1] else set()
 assert used<=std,(n,used)
 ax.append(n+'\t'+','.join(sorted(used)))
 if n in ['IU852FO.Sampler.internal_sampler','IU852FO.printed_bounding_8_5_2']:assert used==std
(out/'axioms.tsv').write_text('name\taxioms\n'+'\n'.join(ax)+'\n')
for m,row in rows.items():
 assert sha(row[1])==row[2] and sha(obj/(m+'.olean'))==row[3]
print('PASS',stage,len(order),'builds,',len(order),'named kernel replays,',len(names),'axiom checks',flush=True)
