"""Verify the archive and optionally check external Git sources. Requires only Python 3."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--book', type=Path, help='absolute checkout of shalunov/math')
parser.add_argument('--packages', type=Path, help='absolute Lake packages directory')
parser.add_argument('--lean-root', type=Path, help='absolute stock Lean release directory')
args = parser.parse_args()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def check(value, label):
    if not value:
        raise ValueError(label)

def rows(name):
    with (Path('final') / (name + '.tsv')).open(encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))

def revision(folder):
    cmd = ['git', '-C', str(folder), 'rev-parse', 'HEAD']
    return subprocess.check_output(cmd, text=True).strip()

for line in Path('SHA256SUMS').read_text().splitlines():
    sha, path = line.split('  ', 1)
    check(digest(Path(path).read_bytes()) == sha, path)

pins = {r['package']: r['revision'] for r in rows('pins')}
if args.book:
    check(revision(args.book) == pins['shalunov/math'], 'book revision')
for r in rows('book-sources'):
    if r['included_path']:
        check(digest(Path(r['included_path']).read_bytes()) == r['excerpt_sha256'], r)
    if args.book:
        data = (args.book / r['public_path']).read_bytes()
        check(digest(data) == r['full_sha256'], r)
        check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest() == r['git_blob'], r)
        if r['lines'] != 'all':
            first, last = map(int, r['lines'].split('-'))
            data = b''.join(data.splitlines(keepends=True)[first-1:last])
        check(digest(data) == r['excerpt_sha256'], r)

graph = rows('dependencies')
checked = set()
custom = ('local', 'shalunov/math')
order = []
paths = {}
for i, r in enumerate(graph, 1):
    check(i == int(r['order']), r)
    deps = [int(s) for s in r['direct_import_rows'].split(',') if s]
    check(all(1 <= d < i for d in deps), r)
    pkg = r['package']
    mod = r['module']
    if pkg in custom:
        direct = [graph[d-1]['module'] for d in deps if graph[d-1]['package'] in custom]
        order.append((mod, pkg, r['path'], r['sha256'], ','.join(direct)))
    if pkg == 'local':
        path = Path(r['path'])
    elif pkg == 'shalunov/math':
        if not args.book:
            continue
        path = args.book / r['path']
    elif pkg == 'lean4':
        if not args.lean_root:
            continue
        path = args.lean_root / 'src/lean' / Path(r['path']).relative_to('src')
    else:
        check(pkg in pins, r)
        if not args.packages:
            continue
        if pkg not in checked:
            check(revision(args.packages / pkg) == pins[pkg], pkg)
            checked.add(pkg)
        path = args.packages / pkg / r['path']
    check(digest(path.read_bytes()) == r['sha256'], path)
    paths[mod] = path

checks = rows('checks')
check(order == [(r['module'], r['package'], r['source'], r['sha256'], r['custom_imports'])
                for r in checks], 'dependency and receipt order')
counts = {p: [0, 0] for p in custom}
for r in checks:
    mod, pkg = r['module'], r['package']
    file = Path(r['receipt'])
    log = file.read_bytes()
    check(digest(log) == r['receipt_sha256'], file)
    check(r['exit'] == '0' and re.search(rb'exit( status | |=)0\n$', log), r)
    check(not re.search(rb'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe)\b', log), r)
    check(r['sha256'].encode() in log, r)
    axs = re.findall(rb'depends on axioms:\s*\[([^\]]*)\]', log)
    check(len(axs) == log.count(b'depends on axioms'), r)
    axs += [b''] * log.count(b'does not depend on any axioms')
    check((axs or pkg=='shalunov/math') and len(axs) == int(r['reports']), r)
    check(all(b' '.join(a.split()) in {b'', b'propext', b'propext, Quot.sound', b'propext, Classical.choice, Quot.sound'} for a in axs), r)
    if mod in paths:
        src = paths[mod].read_bytes()
        check(len(src.splitlines()) == int(r['line_count']), r)
        if pkg != 'shalunov/math':
            check(not re.search(rb'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac)\b', src), r)
            check(len(axs) == src.count(b'#print axioms'), r)
    counts[pkg][0] += 1
    counts[pkg][1] += len(axs)
print(f'OK. {len(graph)} ordered dependency rows. {len(paths)} source files checked.')
for pkg, (modules, reports) in counts.items():
    if modules:
        print(f'{pkg}   {modules} receipts   {reports} axiom reports')

new = [r for r in checks if r['package']=='local']
kernels = rows('kernels')
check([r['module'] for r in new]==[r['module'] for r in kernels], 'kernel coverage')
for r,kr in zip(new,kernels):
    log = Path(r['receipt']).read_bytes()
    check(b'--trust=0 -DwarningAsError=true' in log and not re.search(rb'(error:|warning:)',log),r)
    kl = Path(kr['kernel_receipt']).read_bytes()
    check(digest(kl)==kr['kernel_sha256'],kr)
    check(kl.endswith(('replaying '+r['module']+'\nexit 0\n').encode()),kr)
    check(r['sha256'].encode() in kl and kr['object_sha256'].encode() in kl,kr)
scan = rows('axioms')
check({r['module'] for r in scan}=={r['module'] for r in new},'scan coverage')
for r in scan:
    check(set(r['axioms'].split(',')) <= {'', 'propext', 'Quot.sound','Classical.choice'},r)
print(f'OK. {len(scan)} imported declarations checked and {len(kernels)} successful new-module kernel receipts.')

audit = Path('final/axiom-audit.log').read_text()
check(audit.endswith('exit 0\n'), 'audit status')
for name in ['audit/Axioms.lean', 'final/axioms.tsv']:
    check(digest(Path(name).read_bytes()) in audit, name)
check(len(scan)==79 and len(new)==6, 'declaration or module count')
print('All included local module, kernel and axiom receipts verified.')
