from pathlib import Path as P
import hashlib,subprocess,json,sys,re,os
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
strict='lean -j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'.split()
def run(args,path):
 with open(path,'wb') as f: rc=subprocess.run(args,stdout=f,stderr=subprocess.STDOUT).returncode
 print(' '.join(args),rc,P(path).read_text()[:256],flush=True)
 return dict(command=args,log=path,log_sha256=sha(path),rc=rc)
if __name__=='__main__':
 for n in sys.argv[1:]:
  assert re.fullmatch('IU4102Match[A-Za-z0-9]+',n)
  p='src/'+n+'.lean'; o='obj/'+n+'.olean'
  assert not P(o).exists()
  st=os.statvfs('.')
  assert st.f_frsize*st.f_bavail>67108864
  assert not any((P(x)/(n+'.olean')).exists() for x in os.environ['LEAN_PATH'].split(':')[:-1])
  b=P(p).read_bytes()
  assert b.endswith(b'\n') and not re.search(rb'\b(?:axiom|sorry|admit|opaque|unsafe|partial)\b',b)
  rec=dict(module=n,imports=re.findall(r'^import (\w+)',b.decode(),re.M),source_path=p,source_git=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),source_bytes=len(b),source_sha256=sha(p),object_path=o)
  rec['strict']=run(strict+['--root=src','-o',o,p],'logs/'+n+'.strict.log')
  assert rec['strict']['rc']==0 and P(rec['strict']['log']).read_bytes()==b''
  rec['object_sha256']=sha(o)
  rec['kernel']=run(['leanchecker','--verbose',n],'logs/'+n+'.kernel.log')
  assert rec['kernel']['rc']==0 and P(rec['kernel']['log']).read_text().strip()=='replaying '+n
  rec['theorems']=['IU4102.Native.'+d for d in re.findall(r'^theorem (\S+)',b.decode(),re.M)]
  with open('RESULTS.jsonl','a') as f:print(json.dumps(rec),file=f)


