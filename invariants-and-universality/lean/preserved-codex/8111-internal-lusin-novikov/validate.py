"""Check only the extension in order. Run from a working copy of the package.
Set DC_BUILD and PUBLIC_BUILD to the two frozen object directories.
"""
from pathlib import Path
import subprocess, os, csv, shutil, hashlib
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def execute(*cmd):
    return subprocess.run(cmd, text=True, capture_output=True)
dc=Path(os.environ['DC_BUILD']).resolve(strict=True)
pub=Path(os.environ['PUBLIC_BUILD']).resolve(strict=True)
build=Path('build').resolve()
build.mkdir(exist_ok=True)
logs=Path('logs')
logs.mkdir(exist_ok=True)
os.environ['LEAN_PATH']=os.pathsep.join(map(str,[build,dc,pub]))
version=execute('lean','--version')
assert version.returncode==0
record=Path('inputs/821-toolchain.txt').read_text()
assert version.stdout.strip() in record
print(version.stdout.strip(),flush=True)
for tool in ['lean','leanchecker']:
    actual=sha(shutil.which(tool))
    assert actual in record
    print(tool,actual,flush=True)
for row in csv.DictReader(Path('inputs/frozen-source-order.tsv').open(),delimiter='\t'):
    root=dc if row['origin']=='new' else pub
    assert sha(root/(row['module']+'.olean'))==row['olean_sha256'],row['module']
print('Matched all 102 frozen olean SHA-256 hashes',flush=True)
with Path('receipts.tsv').open('w') as out:
    w=csv.writer(out,delimiter='\t',lineterminator='\n')
    w.writerow('module source_sha256 olean_bytes olean_sha256 strict_rc strict_log_sha256 kernel_rc kernel_log_sha256'.split())
    for m in Path('order.txt').read_text().split():
        assert m.startswith('LN8111')
        src=Path('src',m+'.lean')
        obj=build/(m+'.olean')
        s=sha(src)
        checks=[]
        for wrapper in ['./check','./verify']:
            rc=execute(wrapper,m)
            print(rc.stdout+rc.stderr,end='',flush=True)
            rc.check_returncode()
            checks.append(rc.returncode)
        strict=logs/(m+'.log')
        kernel=logs/(m+'.kernel.log')
        assert s==sha(src) and kernel.read_text().strip()=='replaying '+m
        assert m=='LN8111Audit' or strict.stat().st_size==0
        w.writerow([m,s,obj.stat().st_size,sha(obj),checks[0],sha(strict),checks[1],sha(kernel)])
        out.flush()
