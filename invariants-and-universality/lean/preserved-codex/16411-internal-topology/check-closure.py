"""Validate source, import order, and the exact printed proof against shalunov/math."""
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import sys

pin = '71352c78ab42e428b256e842d20e8d7b39210fb0'
printed = '6fcbf322f7427c66d562949b1380a8b2cf5c36c9'
repo = Path(sys.argv[1]).resolve()
root = Path(__file__).resolve().parent
def git(*args):
    return subprocess.check_output(['git','-C',repo,*args])
tex = 'invariants-and-universality/Source/Boundary-of-Universality.tex'
print(printed, tex)
source = git('show',printed+':'+tex)
print(hashlib.sha256(source).hexdigest())
for n,line in enumerate(source.decode().splitlines()[3785:3791],3786):
    print(n,line)
print('Public commit',pin)
seen = {}
new = []
with (root/'closure.tsv').open() as fp:
    for row in csv.DictReader(fp,delimiter='\t'):
        m,stage,path=row['module'],row['stage'],row['path']
        assert m not in seen
        if stage=='public':
            payload=git('show',pin+':'+path)
        else:
            payload=(root/path).read_bytes()
        assert len(payload)==int(row['bytes'])
        assert hashlib.sha256(payload).hexdigest()==row['sha256']
        assert hashlib.sha1(b'blob '+str(len(payload)).encode()+b'\0'+payload).hexdigest()==row['git_blob']
        imports=re.findall(r'^(?:(?:public|private|meta|all) )*import ([a-zA-Z0-9._]+)',payload.decode(),re.M)
        assert imports==row['direct_imports'].split()
        local={i for i in imports if not i.startswith(('Aesop','Mathlib.','Lean.'))}
        assert local.issubset(seen), (m,local-seen.keys())
        seen[m]=local
        if stage=='new':
            new.append(m)
            assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',payload.decode()),m
        print('PASS',stage,m,row['git_blob'])
assert new==(root/'modules.txt').read_text().split()
used=set()
def walk(m):
    if m in used:return
    used.add(m)
    for i in seen[m]:walk(i)
walk('Corollary16411')
assert used==seen.keys()-{'Kernel','Inspect'},seen.keys()-used
print('PASS',len(used),'modules in the local transitive closure, plus two audit drivers')
