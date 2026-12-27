from pathlib import Path as P
import subprocess,os,hashlib,json
os.chdir('checked-reference')
os.environ['LEAN_PATH']='obj:'+os.environ['LEAN_PATH'].split(':',1)[1]
t=P('Checks.lean').read_text().replace('set_option autoImplicit false','set_option pp.deepTerms true\nset_option pp.maxSteps 1000000\nset_option autoImplicit false')
P('Expanded.lean').write_text(t)
args='lean -j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false Expanded.lean'.split()
with open('logs/expanded.log','wb') as f:rc=subprocess.run(args,stdout=f,stderr=subprocess.STDOUT).returncode
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
text=P('logs/expanded.log').read_text()
info=dict(command=' '.join(args),rc=rc,input_sha256=sha('Expanded.lean'),log_sha256=sha('logs/expanded.log'),elisions=text.count('⋯'))
print(info)
if rc:print(text[:1200]);raise SystemExit(rc)
P('EXPANDED.json').write_text(json.dumps(info,indent=2)+'\n')
print(text[text.index('IU4102.Native.allHeightDisagreement.{'):].split("'IU4102.Native.allHeightDisagreement'")[0][-900:])
