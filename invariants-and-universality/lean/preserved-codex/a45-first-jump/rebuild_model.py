"""Clean model-only rebuild from source, with no prebuilt FirstJump modules on the path."""
import concurrent.futures
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import zipfile

base = Path(__file__).resolve().parent
book = Path(os.environ['RROOT']) / 'build'
build = base / 'build'
srcs = {}
owners = {}
edges = {}
targets = sys.argv[1:] or ['FirstJump.AD', 'FirstJump.ShiftedReceiver',
                            'FirstJump.ModelStatement', 'FirstJump.GenericBridge']

def sha(data):
    return hashlib.sha256(data).hexdigest()

def put(name, data, owner):
    key = re.search(r'(?:^|/)(FirstJump/[\w/]+)\.lean$', name)
    if key is None:
        return
    module = key[1].replace('/', '.')
    if module in srcs and data != srcs[module]:
        raise ValueError(f'conflicting modules {module} from {owner} and {owners[module]}')
    srcs[module] = data
    owners[module] = owner

for line in (base/'provider-sources.sha256').read_text().splitlines():
    digest, filename = line.split()
    path = base / filename
    data = path.read_bytes()
    if sha(data) != digest:
        raise ValueError(f'provider source changed {filename}')
    if filename.endswith('.lean') and any(part in filename for part in (
        'FirstJump-Coding-Internal/', 'FirstJump-Minima-Internal/',
        'FirstJump-Scalar-Internal/', 'FirstJump-Transfer-Internal/',
        'FirstJump-Majorants-Internal/', 'FirstJump-Shifted-Internal/',
        'FirstJump-Transfer-Compatibility/', 'FirstJump-Majorants-Receiver/',
        'FirstJump-StatementAudit/', 'FirstJump-Prescribed/', 'FirstJump-Internal-Estimates/')):
        put(filename, data, filename.split('/')[1])
for line in (base/'INTEGRATION.sha256').read_text().splitlines():
    digest, filename = line.split()
    if filename.startswith('FirstJump/') and filename.endswith('.lean'):
        data = (base / filename).read_bytes()
        if sha(data) != digest:
            raise ValueError(f'source changed {filename}')
        put(filename, data, 'integration')

def visit(module):
    if module in edges:
        return
    text = srcs[module].decode()
    deps = set(re.findall(r'(?m)^\s*(?:public\s+)?import\s+(FirstJump\.[.\w]+)', text))
    edges[module] = deps
    for dep in sorted(deps):
        visit(dep)

for target in targets:
    visit(target)
print(f'{len(edges)} modules from {len(set(owners[k] for k in edges))} inputs', flush=True)
out = Path(tempfile.mkdtemp(dir=build, prefix='isolated-model-'))
src = out / 'sources'
obj = out / 'objects'
env = dict(os.environ, LEAN_PATH=f'{obj}:{book}', LEAN_NUM_THREADS='1')
for module in edges:
    n = module.replace('.', '/')
    f = src / (n + '.lean')
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_bytes(srcs[module])
    (obj / n).parent.mkdir(parents=True, exist_ok=True)

def check(module):
    n = module.replace('.', '/')
    name = n+'.olean'
    dest = obj / name
    res = subprocess.run(['lean', '-j1', '-DwarningAsError=true', '-o', str(dest), n + '.lean'],
        env=env, cwd=src, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if res.returncode:
        raise ValueError(f'{module} failed: {res.stdout.decode()[:1200]}')
    observed = sha(dest.read_bytes())
    if sha((build/name).read_bytes()) != observed:
        raise ValueError(f'object mismatch for {module}')
    return observed

results = {}
pending = set(edges)
running = {}
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    while pending or running:
        for m in sorted(pending):
            if edges[m] <= results.keys():
                pending.remove(m)
                running[pool.submit(check, m)] = m
        if not running:
            raise ValueError(f'import cycle {sorted(pending)}')
        for future in concurrent.futures.wait(running,
                return_when=concurrent.futures.FIRST_COMPLETED).done:
            module = running.pop(future)
            results[module] = future.result()
            if len(results) % 10 == 0:
                print(f'{len(results)} modules matched', flush=True)
with open(build/'isolated-model.tsv', 'w') as table:
    print('module', 'source', 'source SHA-256', 'object SHA-256', sep='\t', file=table)
    for module in sorted(results):
        print(module, owners[module], sha(srcs[module]), results[module], sep='\t', file=table)
print(f'All {len(results)} object hashes match')
