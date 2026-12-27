from pathlib import Path
import hashlib,sys,os,subprocess,shlex
flags='--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false -j3'.split()
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def record(lbl,cmd,files,stdin=None):
 before=[sha(p) for p in files]
 with open('receipt/'+lbl+'.receipt','w') as out:
  print('command',shlex.join(cmd),'<' + stdin if stdin else '',file=out)
  print('LEAN_PATH',os.environ['LEAN_PATH'],file=out)
  for p,h in zip(files,before):print('input',p,h,file=out)
  out.flush()
  r=subprocess.run(cmd,input=Path(stdin).read_bytes() if stdin else None,stdout=out,stderr=subprocess.STDOUT)
  print('exit',r.returncode,file=out)
  if '-o' in cmd and r.returncode==0:
   p=cmd[cmd.index('-o')+1]
   print('output',p,sha(p),file=out)
 print(lbl,r.returncode,flush=True)
 assert [sha(p) for p in files]==before
 if r.returncode:sys.exit(1)
if __name__=='__main__':
 for n in sys.argv[1:]:
  src='src/'+n+'.lean'
  obj='obj/'+n+'.olean'
  last=Path('receipt/'+n+'-strict.receipt')
  if Path(obj).exists() and last.exists() and 'input '+src+' '+sha(src) in last.read_text():old=sha(obj)
  else:old=None
  record(n+'-strict',['lean',*flags,'-R','src','-o',obj,src],[src])
  if old:assert old==sha(obj)
  record(n+'-kernel',['leanchecker','-v',n],[obj])
