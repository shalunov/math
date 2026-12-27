from pathlib import Path
import hashlib,sys,csv,subprocess,os
rev='cfacdbc92e354d4e8bb69b31e30f2c812b5ec7af'
donor='@ORIGINAL_WORKSPACE_ROOT@/Positive1796/donor'
top='invariants-and-universality/lean/preserved-codex/16411-internal-topology'
def src(p):return subprocess.check_output(['git','-C',donor,'show',rev+':'+p])
sha=lambda x:hashlib.sha256(x).hexdigest()
rs={a['module']:a for a in csv.DictReader(src(top+'/closure.tsv').decode().splitlines(),delimiter='\t')}
old={a['module']:a for a in csv.DictReader(open('manifest/providers.tsv'),delimiter='\t')}
mods={}
def visit(x):
 if x in mods or x not in rs:return
 r=rs[x]
 for y in r['direct_imports'].split():visit(y)
 p= (top+'/' if r['stage']!='public' else '')+r['path']
 if x in old:assert old[x]['sha256']==r['sha256'] and old[x]['git_blob']==r['git_blob']
 else:
  b=src(p)
  assert sha(b)==r['sha256'] and hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()==r['git_blob']
 mods[x]=p
visit('InternalTopology16411')
assert len(mods)==55
a=Path('upstream').resolve()
out=open(a/'closure.tsv','w')
def line(*args):print(*args,sep='\t',file=out,flush=True)
line('module','pin','path','git','sha256','role','object_sha256','direct_imports','strict_log_sha256')
for x,p in mods.items():
 r=rs[x];f=a/'objects'/(x+'.olean'); lg=a/'logs'/(x+'.log')
 if x in old:
  role='Positive1796'
  f=Path('@ORIGINAL_WORKSPACE_ROOT@/Positive1796/objects')/(x+'.olean')
  assert sha(f.read_bytes())==old[x]['olean_sha256']
 elif x in ['ActualSecondSignedDTwo','IU1637Cohen']:
  role='FixedCardinal'
  warm=Path('@ORIGINAL_WORKSPACE_ROOT@/FixedCardinal')
  assert sha((warm/'faces1794/imports'/(x+'.lean')).read_bytes())==r['sha256']
  if not f.exists():f.symlink_to(warm/(x+'.olean'))
  assert f.read_bytes()==(warm/'checked.qdd14mst'/(x+'.olean')).read_bytes()
 else:
  role='dependency'
  l=a/'src'/(x+'.lean')
  if not l.exists():l.write_bytes(src(p))
  assert sha(l.read_bytes())==r['sha256']
  if not f.exists():
   print('building missing',x,flush=True)
   cmd=['lean','--trust=0','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true','-o',str(f),l.name]
   with lg.open('w') as o:
    print('+',' '.join(cmd),file=o,flush=True)
    rc=subprocess.run(cmd,cwd=a/'src',stdout=o,stderr=subprocess.STDOUT).returncode
    print('exit',rc,file=o)
   if rc:print(lg.read_text()[:600]);sys.exit(rc)
  assert lg.read_text().endswith('exit 0\n')
 line(x,rev,p,r['git_blob'],r['sha256'],role,sha(f.read_bytes()),r['direct_imports'],sha(lg.read_bytes()) if lg.exists() else '-')
