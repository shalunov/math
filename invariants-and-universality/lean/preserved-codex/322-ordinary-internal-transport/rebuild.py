"""Rebuild from a local public Git repository containing the pinned commit and blobs.
Use the exact Lean and Mathlib environment recorded in receipts/verification.log.
Run as python3 rebuild.py /path/to/math /path/to/new/directory.
"""
from pathlib import Path
import csv, hashlib, os, sys, subprocess

root = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
work = Path(sys.argv[2]).resolve()
work.mkdir(parents=True, exist_ok=False)
build = work / 'build'
build.mkdir()
src = work / 'src'
src.mkdir()
receipts = work / 'receipts'
receipts.mkdir()
env = os.environ.copy()
env['LEAN_PATH'] = str(build) + os.pathsep + env['LEAN_PATH']
lean = ['lean', '--trust=0', '-j1']
strict = lean + ['-DwarningAsError=true']
def run(cmd, cwd=work, stdin=None):
    print(' '.join(map(str,cmd)), flush=True)
    subprocess.run(cmd, env=env, check=True, cwd=cwd, stdin=stdin)
if subprocess.check_output(['lean','--githash']).decode().strip() != 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc':
    sys.exit('wrong Lean commit')
ms = list(csv.DictReader(open(root/'imports.tsv'),delimiter='\t'))
if len(ms)!=165 or len(set(r['module'] for r in ms))!=len(ms):
    sys.exit('incorrect inventory')
if len(sys.argv)>3:
    sys.exit('expected only the repository and a new output directory')
for row in ms:
    m = row['module']
    target = row['origin']=='target'
    path = row['source_path']
    data = (root/path).read_bytes() if target else subprocess.check_output(
        ['git','-C',repo,'show',row['revision']+':'+path])
    if hashlib.sha256(data).hexdigest() != row['source_sha256']:
        sys.exit('source digest mismatch for '+m)
    blob = hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    if blob != row['git_blob']:
        sys.exit('blob mismatch for '+m)
    f = (work if target else src)/(m+'.lean')
    f.write_bytes(data)
    run((strict if target else lean+['-R','src']) +
        ['-o','build/'+m+'.olean',str(f.relative_to(work))])
order = root/'receipts/final.txt'
run(lean+['--run',root/'audit/StrictReplay354.lean',root/'receipts/final-base.txt',order],build)
run(strict+['--run',root/'audit/Empty.lean',order])
run(['leanchecker','-v'] + order.read_text().splitlines())
with open(root/'receipts/inspect.stdin','rb') as inp:
    run(strict+['--stdin'],stdin=inp)

run(['bash',root/'audit/export.sh'])
run(['python3',root/'audit/export_names.py'])
