"""Verify from the preserved object set and two local Git commits.
Usage: python3 verify_from_pins.py /path/to/math /path/to/new-work-directory
Set LEAN_PATH to the 165 verified preserved objects and pinned package roots.
"""
import csv,hashlib,os,subprocess as sp,sys
from pathlib import Path as P
def sha(raw):return hashlib.sha256(raw).hexdigest()
archive=P(__file__).resolve().parent
repo=P(sys.argv[1]).resolve()
work=P(sys.argv[2]).resolve()
work.mkdir(parents=True,exist_ok=False)
for sub in ('build','src','receipts'):(work/sub).mkdir()
env=os.environ.copy()
roots=list(map(P,env['LEAN_PATH'].split(os.pathsep)))
env['LEAN_PATH']=str(work/'build')+os.pathsep+os.pathsep.join(str(p.resolve()) for p in roots)
def run(args,wd=work,stdin=None):
 print(*args,flush=True)
 sp.run(args,check=True,cwd=wd,env=env,stdin=stdin)
assert sp.check_output(['lean','--githash']).decode().strip()=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
rows=list(csv.DictReader((archive/'imports.tsv').open(),delimiter='\t'))
assert len(rows)==len({r['module'] for r in rows})==304
trusted=['lean','--trust=0','-j1']
strict=trusted+['-DwarningAsError=true']
for f in ['targets.txt','internal.txt','export-targets.txt','base.txt']:
 (work/'receipts'/f).write_bytes((archive/'receipts'/f).read_bytes())
for row in rows:
 m=row['module']
 target=row['origin']=='target'
 if target:raw=(archive/row['source_path']).read_bytes()
 else:raw=sp.check_output(['git','-C',repo,'show',row['revision']+':'+row['source_path']])
 if sha(raw)!=row['source_sha256'] or hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()!=row['git_blob']:sys.exit('source mismatch '+m)
 if row['origin']=='preserved':
  obj=next((p/(m+'.olean') for p in roots if (p/(m+'.olean')).is_file()),None)
  if not obj or sha(obj.read_bytes())!=row['olean_sha256']:sys.exit('preserved dependency missing or mismatched '+m)
  continue
 f=(work if target else work/'src')/(m+'.lean')
 f.write_bytes(raw)
 if m=='IU322InternalAD':
  with (archive/'receipts/nominal.stdin').open('rb') as stdin:run(strict+['--stdin'],stdin=stdin)
 run(strict+([] if target else ['-R','src'])+['-o','build/'+m+'.olean',str(f.relative_to(work))])
run(trusted+['--run',archive/'audit/StrictReplay354.lean','../receipts/base.txt','../receipts/targets.txt'],work/'build')
run(['leanchecker','-v','IU322InternalAD','IU322Whole'])
run(strict+['--run',archive/'audit/Empty.lean','receipts/internal.txt'])
with (archive/'receipts/inspect.stdin').open('rb') as stdin:run(strict+['--stdin'],stdin=stdin)
(work/'audit').mkdir()
(work/'audit/export_names.py').write_bytes((archive/'audit/export_names.py').read_bytes())
run(['bash',archive/'audit/export.sh'])
