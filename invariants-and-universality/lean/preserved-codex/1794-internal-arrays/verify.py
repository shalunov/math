#!/usr/bin/env python3
"""Check the source delivery and optionally the pinned Git and Lean inputs."""
from pathlib import Path
import argparse, csv, hashlib, os, re, subprocess
base = Path(__file__).resolve().parent
def require(cond, what):
    if not cond:
        raise SystemExit('Mismatch for ' + str(what))
def rows(name):
    with (base/'manifests'/name).open() as f:
        return list(csv.DictReader(f, delimiter='\t'))
def sha(data):
    return hashlib.sha256(data).hexdigest()
def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def git(repo, *args):
    return subprocess.check_output(['git','-C',str(repo),*args])
def check_source(row, data):
    require(row['sha256']==sha(data) and row['git_blob']==blob(data), row['path'])
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--repo',type=Path,help='local shalunov/math repository containing both pinned commits')
ap.add_argument('--packages',type=Path,help='Lake packages root, for checking external sources and revisions')
ap.add_argument('--warm',action='store_true',help='check the original dependency oleans in LEAN_PATH and Lean sysroot')
args=ap.parse_args()
hashes=(base/'SHA256SUMS').read_text().splitlines()
for line in hashes:
    digest, path = line.split('  ',1)
    require(sha((base/path).read_bytes())==digest, path)
inventory=(base/'receipts/inventory.txt').read_text().splitlines()
closure=rows('closure.tsv')
require(inventory==[r['module'] for r in closure],'loaded module list')
order=(base/'manifests/order.txt').read_text().splitlines()
require(order==[r['module'] for r in rows('delta.tsv')]==inventory[-len(order):],'new module order')
print('Checked',len(hashes),'member hashes and',len(inventory),'inventory entries')
sources={}
for row in rows('delta.tsv'):
    data=(base/row['path']).read_bytes()
    check_source(row,data)
    sources[row['module']]=data
if args.repo:
    for row in rows('print.tsv')+rows('public.tsv'):
        data=git(args.repo,'show',row['commit']+':'+row['path'])
        check_source(row,data)
        if 'module' in row:
            sources[row['module']]=data
    print('Verified print and',len(rows('public.tsv')),'Git source selectors')
edges={(r['module'],r['imports']) for r in rows('imports.tsv') if r['module'] in sources}
require(edges=={(m,s) for m,data in sources.items()
               for s in re.findall(r'^(?:public )?import\s+(\S+)',data.decode(),re.M)},'literal imports')
for m,dep in edges:
    require(inventory.index(dep)<inventory.index(m),m+' imports '+dep)
if args.packages or args.warm:
    sysroot=Path(subprocess.check_output(['lean','--print-prefix']).decode().strip())
if args.packages:
    for row in rows('packages.tsv'):
        require(git(args.packages/row['package'],'rev-parse','HEAD').decode().strip()==row['git_commit'],row['package'])
    for row in closure:
        pkg=row['source']
        if pkg in ('public','delta'):
            continue
        src=(sysroot/'src/lean' if pkg=='lean' else args.packages/pkg)/row['relative_path']
        require(sha(src.read_bytes())==row['sha256'],src)
    print('Verified Lean and Lake sources')
if args.warm:
    roots=[Path(r) for r in os.environ['LEAN_PATH'].split(os.pathsep) if r]+[sysroot/'lib/lean']
    for row in closure:
        if row['source']=='delta':
            continue
        rel=row['module'].replace('.','/')+'.olean'
        file=next((d/rel for d in roots if (d/rel).is_file()),None)
        require(file is not None and sha(file.read_bytes())==row['olean_sha256'],rel)
    print('Verified original dependency objects')
