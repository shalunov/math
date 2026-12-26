"""Resolve the exact project graph, verify source and optionally verify produced objects."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('math', type=Path, help="git checkout containing the pinned shalunov/math commit")
parser.add_argument('project', type=Path, help="Lake project holding the pinned packages")
parser.add_argument('--stage', type=Path, help="new empty directory for selected sources")
parser.add_argument('--objects', type=Path, help="compare all local project objects after compilation")
a = parser.parse_args()

def command(*args):
    return subprocess.check_output([str(p) for p in args])

def rows(name):
    with (root / name).open(encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))

def verify(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError('SHA-256 differs for ' + name)

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

project = rows('order.tsv')
stock = rows('stock.tsv')
main = {r['module'] for r in project}
external = {r['module'] for r in stock}
loaded = (root/'receipts/Loaded.log').read_text().splitlines()
assert len(main) == len(project) == 155 and len(external) == len(stock) == 4785
assert not main & external and main | external == set(loaded)
assert len(loaded) == len(set(loaded))
if a.stage:
    a.stage.mkdir(parents=True, exist_ok=True)
    assert not list(a.stage.iterdir()), "Use a fresh, empty staging directory"
seen = set()
adj = {}
for r in project:
    m, c, p = r['module'], r['git_commit'], r['source_path']
    if c == 'local':
        data = (root / p).read_bytes()
    else:
        assert c == '92b9a32e2e128a06815719ddd8cb05c67257cca6'
        data = command('git', '-C', a.math, 'show', c+':'+p)
    verify(data, r['source_sha256'], m)
    assert len(data) == int(r['bytes']) and blob(data) == r['git_blob'], m
    imports = re.findall(r'^(?:(?:public|meta) )*import\s+([\w.]+)',data.decode(),re.M)
    assert ','.join(imports) == r['imports'] and set(imports) <= seen | external, m
    adj[m] = set(imports) & main
    seen.add(m)
    if a.stage:
        (a.stage / (m+'.lean')).write_bytes(data)
    if a.objects:
        verify((a.objects / (m+'.olean')).read_bytes(), r['object_sha256'], m)
needed = {'IU924'}
for r in reversed(project):
    if r['module'] in needed:
        needed.update(adj[r['module']])
assert needed == main
print("Verified all 155 reachable project inputs in order.", flush=True)
if a.objects:
    assert {p.stem for p in a.objects.glob('*.olean')} == main
    print("Matched every project object.", flush=True)
assert command('lean','--githash').decode().strip() == 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
base = Path(command('lean','--print-prefix').decode().strip())
packages = a.project / '.lake/packages'
for r in json.loads((root/'lake-manifest.json').read_text())['packages']:
    repo = packages / r['name']
    assert command('git','-C',repo,'rev-parse','HEAD').decode().strip() == r['rev'], repo
for r in stock:
    m, q = r['module'], r['package']
    path = m.replace('.', '/') + '.olean'
    if q == 'lean':
        src = base/'src/lean'
        lib = base/'lib/lean'
    else:
        src = packages/q
        lib = src/'.lake/build/lib/lean'
    data = (src/r['source']).read_bytes()
    verify(data, r['source_sha256'], m)
    assert blob(data) == r['git_blob'], m
    verify((lib/path).read_bytes(), r['object_sha256'], m)
print('Matched 4,785 stock sources and objects with pinned package revisions.')
if a.objects:
    for r in rows('receipts/sidecars.tsv'):
        verify((a.objects / r['file']).read_bytes(), r['sha256'], r['file'])
    print('Matched supporting files of split project modules.')
