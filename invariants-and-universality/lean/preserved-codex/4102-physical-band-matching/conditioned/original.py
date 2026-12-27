from pathlib import Path as P
import os,sys,hashlib,zipfile,json,subprocess,shutil
base=P('@ORIGINAL_TMP_ROOT@/iu622-publisher-handoff.HmmWJLyk/IU4102-handoff-20261226/coherent-reindexing')
old=base/'IU4102-coherent-reindexing.zip'
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def write(f,x):P(f).open('xb').write((json.dumps(x,indent=2)+'\n').encode())
assert sha(old.read_bytes())=='a814acabec93db4863d847800998293036bedeb33bff9c9a6381c2f2c1ada236'
n='IU4102FusionConditioned'
with zipfile.ZipFile(old) as z:
 b=z.read('src/'+n+'.lean')
 params=json.loads(z.read('BUILD.json'))
assert sha(b)=='b1ade3b8c7f2045f0afcdb5865fb594b6cc513c6b2ffac69b58a4dcacaa53556' and git(b)=='d8affa49cbbbcb49aa007e689fc5b778855afebd'
assert params['LEAN_PATH'].rsplit(':',1)[1]=='obj'
assert os.environ['LEAN_PATH']==params['LEAN_PATH'].rsplit(':',1)[0]+':'+str(base/'obj')+':'+str(P.cwd()/'obj')
assert os.environ['TMPDIR']==str(P.cwd())
assert all(P(x).is_dir() for x in os.environ['LEAN_PATH'].split(':'))
for a in ('lean_binary','checker_binary'):
 m=params[a]
 assert sha(P(m['path']).read_bytes())==m['sha256']
assert subprocess.check_output(['lean','--version'],text=True).strip()==params['lean']
strict=params['audit_command'][:-1]
source='src/'+n+'.lean'; obj='obj/'+n+'.olean'
P(source).open('xb').write(b)
manifest={k:params[k] for k in ['lean','mathlib','mathlib_imported','lean_binary','checker_binary']}
manifest.update(cwd=str(P.cwd()),LEAN_PATH=os.environ['LEAN_PATH'],TMPDIR=os.environ['TMPDIR'],LEAN_NUM_THREADS=os.environ['LEAN_NUM_THREADS'],source=source,source_bytes=len(b),source_sha256=sha(b),source_git=git(b),module=n,order=527,imports=['IU4102FusionSection'],base=str(old),base_sha256=sha(old.read_bytes()),old_failed_writes='Separate, retained unchanged in base archive')
def run(cmd,tag):
 log='logs/'+tag+'.log'
 with P(log).open('xb') as f:rc=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT).returncode
 txt=P(log).read_bytes()
 manifest[tag]=dict(cmd=cmd,rc=rc,log=log,log_sha256=sha(txt))
 print(tag,rc,txt[:150],flush=True)
 if rc:write('failure.json',manifest);sys.exit(rc)
 return txt
assert run(strict+['--root=src','-o',obj,source],'strict')==b''
manifest.update(obj=obj,obj_sha256=sha(P(obj).read_bytes()),obj_bytes=P(obj).stat().st_size)
print('object',manifest['obj_sha256'],manifest['obj_bytes'],flush=True)
assert run(['leanchecker','--verbose',n],'named').strip()==('replaying '+n).encode()
check='import '+n+'\nset_option autoImplicit false\nset_option relaxedAutoImplicit false\nset_option pp.deepTerms true\nset_option pp.maxSteps 1000000\n#check IU4102.Native.PassingSupply.conditioned\n#print axioms IU4102.Native.PassingSupply.conditioned\n'
P('CheckConditioned.lean').open('x').write(check)
manifest.update(check_source_sha256=sha(check.encode()))
res=run(strict+['CheckConditioned.lean'],'axioms').decode()
assert '⋯' not in res and 'sorryAx' not in res and "[propext, Classical.choice, Quot.sound]" in res
write('Named.json',manifest)
assert run(['leanchecker','--verbose','--fresh',n],'fresh').strip()==('replaying '+n+' with --fresh').encode()
write('Built.json',manifest)
