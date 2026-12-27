"""Strict new-source audit. Supply one or more directories containing the public
provider .olean files in LEAN_PATH. See README.md for the source order and pins."""
from pathlib import Path
import os,shutil,subprocess as sp,hashlib,csv,re,sys
root=Path(__file__).resolve().parent
os.chdir(root)
out=root/(sys.argv[1] if len(sys.argv)>1 else 'checked')
out.mkdir()
obj=out/'obj'
obj.mkdir()
log=out/'logs'
log.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
def digest(p):return sha(Path(p).read_bytes())
dirs=list(map(Path,os.environ['LEAN_PATH'].split(':')))
assert all(d.is_absolute() and d.is_dir() for d in dirs)
env=dict(os.environ,LEAN_PATH=':'.join(str(d) for d in [obj,*dirs]),LEAN_NUM_THREADS="2")
env.pop('LEAN_SRC_PATH',None)
required=set()
public={}
for x in csv.DictReader(open("dependencies.tsv"),delimiter='\t'):
 m=x['module']
 public[m]=x['imports'].split(',') if x['imports'] else []
 assert set(public[m])<=required|{'Lean'}
 required.add(m)
 files=[d/(m+'.olean') for d in dirs if (d/(m+'.olean')).exists()]
 assert len(files)==1,files
 actual=digest(files[0])
 print("PROVIDER",m,x['blob'],actual,'original' if actual==x['olean_sha256'] else 'rebuilt',flush=True)
 if os.getenv('ORIGINAL_PINS'):assert actual==x['olean_sha256']
def run(name,args,cwd=root):
 print('RUN',name, *args,flush=True)
 r=sp.run(args,stdout=sp.PIPE,stderr=sp.STDOUT,cwd=cwd,env=env)
 (log/(name+'.log')).write_bytes(r.stdout)
 print('EXIT',name,r.returncode,sha(r.stdout),flush=True)
 if r.returncode:
  print(r.stdout.decode()[-3000:])
  raise SystemExit(r.returncode)
 return r.stdout.decode()
v=run('version',['lean','--version'])
assert '4.35.0' in v and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v
for cmd in ['lean','leanchecker']:
 print('TOOL',cmd,digest(shutil.which(cmd)),flush=True)
order=Path('order.txt').read_text().splitlines()
assert set(order)=={p.stem for p in Path('src').glob('*.lean')}
assert order[-1]=='K852Final' and len(order)==len(set(order))
pins={}
rows={}
opts=['--trust=0','-DwarningAsError=true','-DautoImplicit=false','-j2']
for m in order:
 p=Path('src')/(m+'.lean')
 b=p.read_bytes()
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|extern|implemented_by|native_decide)\b',b.decode())
 imps=re.findall(r'^import (\w+)',b.decode(),re.M)
 assert set(imps)<=set(pins)|required,imps
 public[m]=imps
 pins[m]=sha(b)
 print('INPUT',p,pins[m],','.join(imps),flush=True)
 s=run('build-'+m,['lean',*opts,'-o',str(obj/(m+'.olean')),p.name],root/'src')
 assert s=='',s
 assert digest(p)==pins[m]
 h=digest(obj/(m+'.olean'))
 print('OBJECT',m,h,flush=True)
 rows[m]=[m,str(p),pins[m],h,','.join(imps),digest(log/('build-'+m+'.log'))]
reach=set()
def visit(m):
 if m in reach or m=='Lean':return
 reach.add(m)
 for n in public[m]:visit(n)
visit(order[-1])
assert reach==set(order)|required
for m in order:
 s=run('kernel-'+m,['leanchecker','--verbose',m])
 assert s.strip()=='replaying '+m,s
 rows[m].append(digest(log/('kernel-'+m+'.log')))
(out/'manifest.tsv').write_text('module\tsource\tsource_sha256\tolean_sha256\timports\tbuild_log_sha256\tkernel_log_sha256\n'+
 '\n'.join('\t'.join(v) for v in rows.values())+'\n')
ctrl=Path('Audit.lean')
print('CONTROL',digest(ctrl),flush=True)
s=run('audit',['lean',*opts,ctrl.name])
assert not re.search('warning:|error:|sorryAx',s)
names=re.findall(r'^#print axioms (\S+)',ctrl.read_text(),re.M)
assert len(set(names))==len(names) and names[-1]=='IU852FO.all_fibres_on_fair_tapes'
std={'propext','Classical.choice','Quot.sound'}
ax=[]
for n in names:
 m=re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s)
 assert m,n
 used=set(re.split(r',\s*',m[1].strip())) if m[1] else set()
 assert used<=std,(n,used)
 ax.append(n+'\t'+','.join(sorted(used)))
 if n==names[-1]:assert used==std
(out/'axioms.tsv').write_text('name\taxioms\n'+'\n'.join(ax)+'\n')
for m,pin in pins.items():
 assert digest(Path('src')/(m+'.lean'))==pin
 assert digest(obj/(m+'.olean'))==rows[m][3]
print('PASS',len(order),'builds,',len(order),'named kernel replays,',len(names),'axiom checks',flush=True)
