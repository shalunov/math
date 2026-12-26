import os,sys,hashlib,subprocess as sp,datetime as dt,pathlib as pl,json
P=pl.Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
 b=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for n in sys.argv[1:]:
 p=P('src')/(n+'.lean');obj=P('obj')/(n+'.olean'); log=P('receipts')/(n+'.log'); receipt=log.with_suffix('.json')
 args=['lean','--root=src','-j3','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',str(obj),str(p)]
 if receipt.exists() and json.loads(receipt.read_text())['sha256']==sha(p) and obj.exists() and json.loads(receipt.read_text())['exit']==0:raise SystemExit('unchanged: '+n)
 tim=dt.datetime.now(dt.timezone.utc).isoformat()
 res=sp.run(args,stdout=sp.PIPE,stderr=sp.STDOUT)
 log.write_bytes(res.stdout)
 receipt.write_text(json.dumps(dict(utc=tim,args=args,exit=res.returncode,sha256=sha(p),git_blob=blob(p),log_sha256=sha(log),object_sha256=sha(obj) if not res.returncode else None),indent=2)+'\n')
 print(n,res.returncode)
 if res.returncode: print(res.stdout.decode());sys.exit(res.returncode)
