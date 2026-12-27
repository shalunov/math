"""Verify the extension with LEAN_PATH containing the locked provider objects."""
from bind import P,sha,git,read,table,tsv,srcim
import os,subprocess,shutil
def run(*cmd):
 c=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 print(c.stdout.decode(),end='',flush=True)
 c.check_returncode()
 return c.returncode
for name in ['logs','build']:P(name).mkdir(exist_ok=True)
paths=[P(p).resolve(strict=True) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
os.environ['LEAN_PATH']=os.pathsep.join(map(str,[P('build').resolve()]+paths))
run('lean','--version')
for tool in ['lean','leanchecker']:
 h=sha(read(shutil.which(tool)))
 assert h in P('inputs/821-toolchain.txt').read_text()
 print(tool,h,flush=True)
base=table('inputs/imports.tsv')
for r in base:
 m=r['module']
 used=next(p/(m+'.olean') for p in paths if (p/(m+'.olean')).is_file())
 assert sha(read(used))==r['olean_sha256'],m
print('Verified',len(base),'imported objects by SHA-256.',flush=True)
order=P('order.txt').read_text().split()
assert len(order)==5 and order[-1]=='K8111Audit'
rows=[]
for m in order:
 assert m.startswith('K8111')
 f='src/'+m+'.lean'
 src=read(f)
 rc=run('./check',m)
 k=run('./verify',m)
 obj=read('build/'+m+'.olean')
 strict=read('logs/'+m+'.log')
 kernel=read('logs/'+m+'.kernel.log')
 assert read(f)==src and (m=='K8111Audit' or not strict)
 assert kernel.strip()==('replaying '+m).encode()
 rows.append(dict(module=m,revision='new',path=f,git_blob=git(src),imports=','.join(srcim(src)),source_sha256=sha(src),olean_bytes=len(obj),olean_sha256=sha(obj),strict_rc=rc,strict_log_sha256=sha(strict),kernel_rc=k,kernel_log_sha256=sha(kernel)))
tsv('receipts.tsv',rows)
tsv('source-order.tsv',base+[{k:r[k] for k in base[0]} for r in rows])
