"""Check a source delivery. Run the new proofs only with the explicit --check-new option.

Usage: python3 verify.py MATH_GIT CLONE_OF_MATHLIB [--check-new NEW_OUTPUT_DIRECTORY]
Run inside the pinned Lean environment. LEAN_PATH must already resolve the 140
published module objects. This script never builds or replays those modules.
"""
from pathlib import Path
import argparse
import hashlib
import os
import subprocess as sp

root = Path(__file__).resolve().parent
flags = ['--trust=0', '-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-DwarningAsError=true']
pin = '1c0e64a049f92c85189bf3eb685820ef40514e41'
base = 'invariants-and-universality/lean/'
mathlib = '56a005855ea17e0b0958f73ec801ae140b0a1679'
lean = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('repo', type=Path)
parser.add_argument('mathlib', type=Path)
parser.add_argument('--check-new', type=Path, metavar='OUT')
args = parser.parse_args()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(ok, what):
    if not ok:
        raise SystemExit('Failed check for ' + str(what))

def rows(path):
    return (line.split('\t') for line in (root/path).read_text().splitlines())

def git(path, *cmd):
    return sp.check_output(['git', '-C', path, *cmd])

for line in (root/'SHA256SUMS').read_text().splitlines():
    h, path = line.split('  ', 1)
    require(sha((root/path).read_bytes()) == h, path)
require(git(args.mathlib, 'rev-parse', 'HEAD').decode().strip() == mathlib, 'Mathlib')
require(lean in sp.check_output(['lean', '--version'], text=True), 'Lean')
tree = {}
for row in git(args.repo, 'ls-tree', '-r', pin, '--', base).decode().splitlines():
    obj, path = row.split('\t', 1)
    tree[path[len(base):]] = obj.split()[2]
module_paths = [Path(x).resolve() for x in os.getenv('LEAN_PATH', '').split(os.pathsep) if x]
original_objects = {n:h for n,h,_ in rows('receipts/objects.tsv')}
mismatch = []
missing = []
for n, path, blob, size, h, imports, state in rows('stock.tsv'):
    require(tree[path] == blob, path)
    source = git(args.repo, 'cat-file', 'blob', blob)
    require(sha(source) == h and len(source) == int(size), n)
    obj = next((d/(n+'.olean') for d in module_paths if (d/(n+'.olean')).is_file()), None)
    if obj is None:
        missing.append(n)
    elif sha(obj.read_bytes()) != original_objects[n]:
        mismatch.append(n)
for path, blob, size, h in rows('receipts/original-public-records.tsv'):
    require(tree[path] == blob, path)
    original = git(args.repo, 'cat-file', 'blob', blob)
    require(len(original) == int(size) and sha(original) == h, path)
print('Package files and public Git sources verified')
if missing or mismatch:
    print('Missing object inputs', missing)
    print('Locally different objects', mismatch)
if args.check_new is None:
    raise SystemExit(0)
require(not missing and not mismatch, 'recorded import objects for exact replay')
out = args.check_new.resolve()
out.mkdir(parents=True, exist_ok=False)
env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str, [out] + module_paths)))
order = (root/'modules.txt').read_text().splitlines() + ['AuditConcrete16412']
require(len(order) == 11 and all(n.endswith('16412') for n in order), 'target list')

def run(cmd, cwd, log):
    print(' '.join(map(str, cmd)), flush=True)
    with (out/log).open('wb') as f:
        sp.run(cmd, cwd=cwd, env=env, check=True, stdout=f, stderr=sp.STDOUT)

for n in order:
    run(['lean', *flags, '-o', out/(n+'.olean'), n+'.lean'], root/'src', n+'.strict.log')
    run(['leanchecker','--verbose',n], out, n+'.named.log')
run(['lean', *flags, '--run', 'KernelConcrete16412.lean'], root, 'kernel.log')
print('New proofs, named checks and independent kernel passed')
