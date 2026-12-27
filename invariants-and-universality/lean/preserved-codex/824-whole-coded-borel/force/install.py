from resolve import *
import time
for name,r in order.items():
 f=base/'src'/(name+'.lean')
 o=base/'obj'/(name+'.olean')
 if name=='CohenModel':
  assert any((P(x)/o.name).is_file() and sha(P(x)/o.name)==r['object_sha256'] for x in os.environ['LEAN_PATH'].split(':'))
  continue
 if o.exists():
  assert sha(o)==r['object_sha256'];continue
 for m in r['imports']:
  if m.startswith('Mathlib'):
   while not any((P(l)/(m.replace('.','/')+'.olean')).is_file() for l in os.environ['LEAN_PATH'].split(':')):
    print('waiting for',m,flush=True)
    time.sleep(10)
 args=['lean','-t0','-j1','-DwarningAsError=true','-R',str(base/'src'),'-o',str(o),str(f)]
 p=subprocess.run(args,capture_output=True,text=True)
 (base/'install'/(name+'.log')).write_text(repr(args)+'\n'+p.stdout+p.stderr+'\nexit '+str(p.returncode))
 if p.returncode:
  print(name,(p.stdout+p.stderr)[-900:]);exit(p.returncode)
 print(name,sha(o)==r['object_sha256'],flush=True)
