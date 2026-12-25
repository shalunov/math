#!/usr/bin/env python3
"""Compare the deliverable against the authorized earlier source and the two draft files.
Usage: python3 compare.py SubmodularCubeRoot-Pass2.zip CubeRootModel.lean CubeRootTargets.lean
The last two arguments refer to the ORIGINAL draft files, not this distribution.
"""
from pathlib import Path
import difflib
import hashlib
import sys
import zipfile

def sha(x):
    return hashlib.sha256(x).hexdigest()

archive, model, targets = (Path(p).resolve() for p in sys.argv[1:])
root = Path(__file__).resolve().parent
assert sha(archive.read_bytes()) == "20f36c0002b5169b170a78120d3eca1a4e77e5f662bf5d52f2f0675cf38847f5"
assert sha(model.read_bytes()) == "f2d944d71d0447a4c1cd9542e948e17ca2ce703d5892eb2d1e590100d329d4dc"
assert sha(targets.read_bytes()) == "791cf9ba3caffbfe0b922e48e279b58a4280160d2d5ab67c14e8e3c4eeb87ae8"
with zipfile.ZipFile(archive) as z:
    prior = {n:z.read(n) for n in z.namelist() if n.startswith('Solution/') and n.endswith('.lean')}
    for path in ['Solution.lean','source/cube-root-learning.tex','lean-toolchain','lakefile.toml','lake-manifest.json','Audit.lean']:
        prior[path]=z.read(path)
prior['CubeRootModel.lean']=model.read_bytes()
prior['CubeRootTargets.lean']=targets.read_bytes()
names=set(prior)|{str(f.relative_to(root)) for f in [*root.glob('*.lean'),*root.glob('Solution/*.lean')]}
for path in sorted(names):
    now=(root/path).read_bytes()
    state='unchanged' if prior.get(path)==now else 'modified' if path in prior else 'added'
    print(f"{state:10} {sha(now)}  {path}")
    if path.startswith('Solution/') or path in ['Solution.lean','source/cube-root-learning.tex','lean-toolchain','CubeRootTargets.lean']:
        assert state == 'unchanged'
    if path == 'CubeRootModel.lean':
        assert prior[path].split(b'\n',1)[1]==now.split(b'\n',4)[4]
    if state=='modified' and path!='Audit.lean':
        print(''.join(difflib.unified_diff(prior[path].decode().splitlines(keepends=True),
                    now.decode().splitlines(keepends=True),fromfile='before/'+path,tofile='after/'+path)))
print("All original Solution proof modules and the paper agree byte for byte.")
print("The draft model differs only in imports. The three draft statements agree byte for byte.")
