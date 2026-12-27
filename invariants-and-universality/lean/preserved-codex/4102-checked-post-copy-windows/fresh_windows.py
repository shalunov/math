from pathlib import Path as P
import os,sys,subprocess,hashlib,json
os.chdir('checked-windows')
os.environ['LEAN_PATH']='obj:'+os.environ['LEAN_PATH'].rsplit(':',1)[0]
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
name='IU4102AllHeightWindows'
args=['leanchecker','--verbose','--fresh',name]
log='logs/'+name+'.fresh.log'
with open(log,'xb') as out:
 rc=subprocess.run(args,stdout=out,stderr=subprocess.STDOUT).returncode
item=dict(command=' '.join(args),source_sha256=sha('src/'+name+'.lean'),object_sha256=sha('obj/'+name+'.olean'),rc=rc,log=log,log_sha256=sha(log))
P('FRESH.json').write_text(json.dumps(item,indent=2)+'\n')
print(item,P(log).read_text()[-500:])
sys.exit(rc)
