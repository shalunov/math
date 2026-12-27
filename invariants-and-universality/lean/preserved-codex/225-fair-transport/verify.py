"""Verify the new modules only, against a pre-existing, pinned dependency directory."""
from pathlib import Path
from hashlib import sha256,sha1
import csv,json,os,re,subprocess,sys,platform,tempfile
root=Path.cwd()
def sha(p):return sha256(p.read_bytes()).hexdigest()
def write(p,s):
 with p.open('x',encoding='utf-8') as f:f.write(s)
tools=Path('{original-workspace-root}/lean/bin') if 'LEAN_BIN' not in os.environ else Path(os.environ['LEAN_BIN'])
caches=[Path(p).resolve() for p in os.environ.get("INPUT_OBJECTS","deps/obj:{original-workspace-root}/internal225/verify-7pq44naz/obj:{original-workspace-root}/internal225/deps/checked/obj:{original-workspace-root}/iu823-decl-cache/checked/obj").split(":")]
out=Path(tempfile.mkdtemp(prefix='verify-',dir=root))
obj=out/'obj'
obj.mkdir()
lpath=[obj]+caches
env={'PATH':str(tools)+':/usr/bin:/bin','LANG':'C.UTF-8','LEAN_PATH':':'.join(map(str,lpath))}
def run(*args):
 proc=subprocess.run(args,env=env,capture_output=True)
 data=proc.stdout+proc.stderr
 if proc.returncode:sys.exit(str(args)+'\n'+data.decode())
 return data.decode()
version=run('lean','--version').strip()
assert '4.35.0' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
sysroot=Path(run('lean','--print-prefix').strip())/'lib/lean'
def provider(m,expected):
 paths=[p/(m+'.olean') for p in lpath+[sysroot] if (p/(m+'.olean')).is_file()]
 assert len(paths)==1 and paths[0]==expected,(m,paths)
 return paths[0]
lines=[version,platform.platform(),'LEAN_PATH='+env['LEAN_PATH'],'Stock='+str(sysroot)]
table=list(csv.DictReader(open('dependencies.tsv'),delimiter='\t'))
providers={}
for r in table:
 m=r['module']
 p=next(b/(m+'.olean') for b in caches if (b/(m+'.olean')).is_file())
 provider(m,p)
 assert sha(p)==r['object_sha256']
 providers[m]=p
 f=Path(r['path'])
 if not f.exists():
  if r['path'].startswith('prior/'): f=Path('../internal225',r['path'][6:])
  else: f=next(b/f.name for b in map(Path,('../iu823-decl-cache','../internal225/deps','deps')) if (b/f.name).is_file())
 data=f.read_bytes()
 assert sha(f)==r['sha256'] and sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==r['git_blob']
 lines.append('UNIQUE '+m+' '+str(p)+' '+sha(p)+' source '+sha(f))
for tool in ['lean','leanchecker']:lines.append('TOOL '+tool+' '+sha(tools/tool))
write(out/'providers.log','\n'.join(lines)+'\n')
flags=['--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
sources=list(csv.DictReader(open('source-order.tsv'),delimiter='\t'))
with (out/'build.log').open('x') as log:
 for row in sources:
  m=row['module'];p=Path(row['path'])
  assert sha(p)==row['sha256'] and p.stem==m
  dep=run('lean','--deps',str(p)).splitlines()
  deps=[str(providers[x]) for x in row['imports'].split(',')]
  assert [k for k in dep if not k.endswith('/Init.olean')]==deps,dep
  dest=obj/(m+'.olean')
  args=['lean',*flags,'-R','src','-o',str(dest),str(p)]
  print('INPUT',p,sha(p),'IMPORTS',*deps,file=log,flush=True)
  print('RUN',*args,file=log,flush=True)
  data=run(*args)
  assert data=='' and sha(p)==row['sha256']
  providers[m]=provider(m,dest)
  print('EXIT 0',m,sha(dest),file=log,flush=True)
  print(m,'strict',flush=True)
with (out/'kernel.log').open('x') as log:
 for row in sources:
  m=row['module'];p=Path(row['path'])
  assert sha(p)==row['sha256']
  args=['leanchecker','-v',m]
  print('RUN',*args,'source',sha(p),'object',sha(obj/(m+'.olean')),file=log,flush=True)
  data=run(*args)
  assert data.strip()=='replaying '+m,data
  print(data.strip(),'EXIT 0',file=log,flush=True)
  print(m,'kernel',flush=True)
audit=Path('receipts/Audit.lean')
args=['lean',*flags,str(audit)]
data=run(*args)
write(out/'audit.log',data)
names=re.findall(r'^#print axioms (\S+)',audit.read_text(),re.M)
found=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",data,re.M)
assert [n for n,_ in found]==names and all(set(a.split(', ')) <= {'','propext','Classical.choice','Quot.sound'} for _,a in found)
write(out/'status.log','RUN '+' '.join(args)+'\nAUDIT '+sha(audit)+' EXIT 0\n'+str(len(names))+' named theorems, axioms contained in propext Classical.choice Quot.sound\n'+str(len(sources))+' strict modules and separate kernel checks. No dependency replay.\n')
print('PASS',len(names),out)
