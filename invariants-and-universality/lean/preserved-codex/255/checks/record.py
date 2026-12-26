from pathlib import Path as P
import hashlib, datetime as dt, json, subprocess,sys
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
modules=P('order.txt').read_text().splitlines()
for name in sys.argv[1:]:
 assert name in ('Kernel','Order')
 checker=P('checks')/(name+'.lean')
 log=P('receipts')/(name+'.log')
 rec=log.with_suffix('.json')
 if rec.exists() and json.loads(rec.read_text())['exit']==0: raise SystemExit('recorded already')
 objects={p[:-5]:sha(P('obj')/(p[:-5]+'.olean')) for p in modules}
 for m,identity in objects.items():
  r=json.loads((P('receipts')/(m+'.json')).read_text())
  assert r['exit']==0 and r['object_sha256']==identity and r['sha256']==sha(P('src')/(m+'.lean'))
 args=['lean','-j3','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','--run',str(checker)]
 utc=dt.datetime.now(dt.timezone.utc).isoformat()
 with log.open('wb') as stream:
  proc=subprocess.run(args,stdout=stream,stderr=subprocess.STDOUT)
 rec.write_text(json.dumps(dict(utc=utc,args=args,exit=proc.returncode,sha256=sha(checker),log_sha256=sha(log),order_sha256=sha(P('order.txt')),objects=objects),indent=2)+'\n')
 print(name,proc.returncode,flush=True)
 if proc.returncode:
  print(log.read_text()[-1500:]);sys.exit(proc.returncode)
