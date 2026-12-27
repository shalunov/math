#!/usr/bin/env python3
"""Validate receipts and optionally build and kernel-check the new modules over the exact warm imports."""
import argparse, csv, hashlib, json, os, re, shutil, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--warm',nargs='+',type=Path,help='roots of the prebuilt upstream objects')
parser.add_argument('--jobs',type=int,default=2)
parser.add_argument('--objects-only',action='store_true',help='verify warm imports without recompiling the delta')
args=parser.parse_args()
def require(value,why):
    if not value: raise RuntimeError(why)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def out(*cmd): return subprocess.check_output(cmd,text=True).strip()
def load(name): return list(csv.DictReader((root/name).open(),delimiter='\t'))
def imports(r): return set(filter(None,r['imports'].split(',')))
def axioms(t):
    return {n:[] if not s else [x.strip().replace('.{u}','') for x in s.split(',')]
        for n,s in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",t)}
rows=load('sources.tsv')
local={r['module']:r for r in rows if r['kind']=='new'}
pinned=load('pins.tsv')
require(len(rows)==525 and len(local)==37 and len(pinned)==488 and rows==pinned+list(local.values()),'module counts')
require([r['module'] for r in rows]==(root/'complete-order.txt').read_text().splitlines(),'complete source order')
graph={r['module']:set(filter(None,r['direct_imports'].split(','))) for r in load('receipts/imports.tsv')}
require(len(graph)==4149 and 'AuditSigned1639' not in graph and 'IU1636Successive' not in graph,'production imports')
for r in rows[:-1]:
    require(graph[r['module']]-{'Init'}==imports(r)|set(filter(None,r['external_imports'].split(','))),'import mismatch '+r['module'])
require(list(local.values())==load('delta.tsv'),'delta mismatch')
require(list(local)==(root/'order.txt').read_text().splitlines(),'local source order')
if (root/'SHA256SUMS').is_file():
    subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],check=True,cwd=root)
for r in rows:
    data=(root/r['path']).read_bytes()
    git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    require(git_blob==r['git_blob'],r['module']+' Git blob')
    require(sha(root/r['path'])==r['sha256'],r['module']+' changed')
seen=set()
for r in rows:
    m=r['module']
    require(m not in seen and imports(r)<=seen,'source order '+m)
    seen.add(m)
    if r['kind']=='pinned':
        require(r['commit']=='1c0e64a049f92c85189bf3eb685820ef40514e41','pin '+m)
    else: require(m in local,'unknown module '+m)
checks=load('receipts/checks.tsv')
require([r['module'] for r in checks]==list(local),'check order')
for r in checks:
    m=r['module']
    p=root/'receipts'/(m+'.log')
    require(sha(p)==r['log_sha256'] and r['sha256']==local[m]['sha256']
        and r['object_sha256']==local[m]['object_sha256'],'receipt mismatch '+m)
    text=p.read_text()
    require(('replaying '+m+'\n') in text and text.endswith('PASS\n') and text.count('exit 0\n')==2
        and r['sha256'] in text and r['object_sha256'] in text,'invalid check '+m)
expected=json.loads((root/'receipts/axioms.json').read_text())
edges=(root/'receipts/reachability.txt').read_text().splitlines()
def audit(text):
    require(axioms(text)==expected and len(expected)==277,'axiom audit')
    require({x for l in expected.values() for x in l}<={'propext','Classical.choice','Quot.sound'},'axiom list')
    require(len(edges)==56 and all(s in text for s in edges),'proof dependency audit')
audit((root/'receipts/AuditSigned1639.log').read_text())
print('PASS sources, receipts, proof dependencies, axioms',flush=True)
if not args.warm: raise SystemExit(0)
require(args.jobs>0,'--jobs must be positive')
require(out('lean','--githash')=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc','Lean 4.35.0')
paths=[Path(p).resolve() for p in os.getenv('LEAN_PATH','').split(os.pathsep) if p]
math=next(p for p in paths if (p/'Mathlib/SetTheory/Cardinal/Regular.olean').is_file()).parents[3]
require(out('git','-C',math,'rev-parse','HEAD')=='56a005855ea17e0b0958f73ec801ae140b0a1679','Mathlib pin')
require(sha(math/'lake-manifest.json')=='6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147','Mathlib dependency manifest')
warm=[p.resolve() for p in args.warm]
for r in load('receipts/sidecars.tsv'):
    side=next((p/r['file'] for p in warm if (p/r['file']).is_file()),None)
    require(side and sha(side)==r['sha256'],r['file']+' sidecar mismatch')
for r in pinned:
    m=r['module']
    rel=Path(m.replace('.','/')+'.olean')
    obj=next((p/rel for p in warm if (p/rel).is_file()),None)
    require(obj and sha(obj)==r['object_sha256'],m+' warm import missing or changed')
print('PASS',len(pinned),'pinned warm objects and sidecars',flush=True)
if args.objects_only: raise SystemExit(0)
b=Path(tempfile.mkdtemp(prefix='signed-new-',dir=root.parent))
build=b/'src';logs=b/'logs';build.mkdir();logs.mkdir()
print(b,flush=True)
warm=[p.resolve() for p in args.warm]
done=set()
for r in rows:
    m=r['module']
    if m in local:
        shutil.copyfile(root/r['path'],build/(m+'.lean'))
        continue
    rel=Path(m.replace('.','/')+'.olean')
    obj=next((p/rel for p in warm if (p/rel).is_file()),None)
    require(obj and sha(obj)==r['object_sha256'],m+' warm import missing or changed')
    done.add(m)
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[build]+warm+paths)))
flags=['lean','-j1','-t0','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
def run(cmd,log):
    print('$',' '.join(cmd),file=log,flush=True)
    result=subprocess.run(cmd,cwd=build,env=env,stdout=log,stderr=subprocess.STDOUT)
    print('exit',result.returncode,file=log,flush=True)
    require(result.returncode==0,log.name)
def verify(m):
    with (logs/(m+'.log')).open('w') as log:
        run(flags+['-o',m+'.olean',m+'.lean'],log)
        run(['leanchecker','--verbose',m],log)
    require('replaying '+m+'\n' in (logs/(m+'.log')).read_text(),m+' missing named replay')
    print('PASS',m,flush=True)
todo=dict(local);running={}
with ThreadPoolExecutor(args.jobs) as pool:
    while todo or running:
        for m in list(todo):
            if len(running)>=args.jobs: break
            if imports(todo[m])<=done:
                running[pool.submit(verify,m)]=m
                del todo[m]
        require(running,'bad dependency order')
        for task in wait(running,return_when=FIRST_COMPLETED)[0]:
            task.result()
            done.add(running.pop(task))
audit((logs/'AuditSigned1639.log').read_text())
shutil.copyfile(root/'ProbeImports.lean',build/'ProbeImports.lean')
with (logs/'ProbeImports.log').open('w') as log:
    run(flags+['ProbeImports.lean'],log)
graph={m:set(filter(None,v.split(','))) for m,v in csv.reader(
    (logs/'ProbeImports.log').read_text().splitlines()[1:-1],delimiter='\t')}
report='module\tdirect_imports\n'+''.join(m+'\t'+','.join(sorted(v))+'\n' for m,v in sorted(graph.items()))
require(report==(root/'receipts/imports.tsv').read_text(),'actual Lean imports differ')
print('PASS',len(local),'new checks,',len(graph),'production imports,',len(expected),'axiom reports')
