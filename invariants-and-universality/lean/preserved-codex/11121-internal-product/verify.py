#!/usr/bin/env python3
"""Strict compilation and named replay of the new source only."""
from pathlib import Path
import argparse,concurrent.futures,hashlib,json,os,re,subprocess
parser=argparse.ArgumentParser()
for key in ['native','native-build','mathlib','published','public-build','prior-build','stage-build','donors','donor-build','prior','work']:
    parser.add_argument('--'+key,type=Path,required=True)
parser.add_argument('--jobs',type=int,default=2)
args=parser.parse_args()
here=Path(__file__).resolve().parent
work=args.work.resolve()
work.mkdir(parents=True,exist_ok=False)
obj=work/'fresh'
logs=work/'receipts'
obj.mkdir();logs.mkdir()
native=args.native.resolve()
nb=args.native_build.resolve()
stock=args.mathlib.resolve()
psrc=args.published.resolve()
pub=args.public_build.resolve()
prior=args.prior_build.resolve()
stage=args.stage_build.resolve()
donors=args.donors.resolve()
db=args.donor_build.resolve()
pre=args.prior.resolve()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def file(m,ext):return Path(m.replace('.','/')+ext)
ver=subprocess.check_output(['lean','--version'],text=True)
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in ver and '4.35.0' in ver
assert (stock/'lean-toolchain').read_bytes()==(here/'lean-toolchain').read_bytes()
assert sha(stock/'lake-manifest.json')=='6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147'
pkgs=json.loads((stock/'lake-manifest.json').read_text())['packages']
roots=[stock]+[stock/'.lake/packages'/p['name'] for p in pkgs]
libs=[r/'.lake/build/lib/lean' for r in roots if (r/'.lake/build/lib/lean').is_dir()]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj,nb,db,stage,prior,pub]+libs)),LEAN_NUM_THREADS='2')
def rows(name):return [r.split('\t') for r in (here/name).read_text().splitlines()]
basepin='29fd6902669998c50635824037f9ff843eaaa9ea'
newpin='1c0e64a049f92c85189bf3eb685820ef40514e41'
def oldrows(name):return [r.split('\t') for r in (pre/name).read_text().splitlines()]
legacy=oldrows('providers.tsv')
extra=[r.split('\t') for r in (native/'providers.tsv').read_text().splitlines()]
prev=(native/'modules.txt').read_text().splitlines()
public=[r[0] for r in legacy]
base=(pre/'required-order.txt').read_text().splitlines()
stages=(pre/'modules.txt').read_text().splitlines()
external=[r[0] for r in extra]
mods=(here/'modules.txt').read_text().splitlines()
order=public+base+stages+external+prev+mods
assert len(order)==len(set(order))
old={m:(s,b) for m,s,b in [line.split('\t') for line in (native/'verification/receipts/build-order.tsv').read_text().splitlines()]}
assert list(old)==public+base+stages+external+prev
assert len(old)==204
assert set(p.stem for p in (here/'src').glob('*.lean'))==set(mods)
def source(m):
    root=psrc if m in public else pre/'required' if m in base else pre/'src' if m in stages else donors if m in external else native/'src' if m in prev else here/'src'
    return root/file(m,'.lean')
def target(m):
    root=pub if m in public else prior if m in base else stage if m in stages else db if m in external else nb if m in prev else obj
    return root/file(m,'.olean')
where={}
for m,path,g,n,expected in legacy+extra:
    p=source(m)
    assert sha(p)==expected and p.stat().st_size==int(n),m
    assert hashlib.sha1(b'blob '+n.encode()+b'\0'+p.read_bytes()).hexdigest()==g,m
    where[m]=(basepin if m in public else newpin)+'/invariants-and-universality/lean/'+path
deps={}
core=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'lib/lean'
stockdeps=set()
for m in order:
    s=source(m)
    text=s.read_text()
    deps[m]=re.findall(r'^(?:public |private )?import (?:all )?([.a-zA-Z0-9_]+)',text,re.M)
    for d in deps[m]:
        if d in order:
            assert order.index(d)<order.index(m),(d,m)
        else:
            assert d.startswith(('Mathlib.','Init.')),d
            owner=[p for p in [nb,db,stage,pub,prior,core]+libs if (p/file(d,'.olean')).exists()]
            assert len(owner)==1 and owner[0] in [core]+libs,d
            stockdeps.add((d,sha(owner[0]/file(d,'.olean'))))
    hits=[p/file(m,'.olean') for p in [nb,db,stage,pub,prior,core]+libs if (p/file(m,'.olean')).exists()]
    if m in old:
        assert hits==[target(m)],m
        assert old[m][0]==sha(s),m
    else:
        assert not hits,m
        assert not re.search(r'(?m)^\s*(axiom|opaque|unsafe|partial|extern)\b|\b(sorry|admit|sorryAx|native_decide|implemented_by)\b',text),m
(logs/'imports.json').write_text(json.dumps(deps,indent=2)+'\n')
(logs/'stock-direct.tsv').write_text(''.join(m+'\t'+s+'\n' for m,s in sorted(stockdeps)))
(logs/'toolchain.txt').write_text(ver+'Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679\n'
    +'LEAN_PATH fresh, native, 54 donors, stage, prior, published, Mathlib, then packages in lake-manifest order\n'
    +'\n'.join(x['name']+' '+x['rev'] for x in pkgs)+'\n')
def check(m):
    cmd=['lean','-j1','-t0','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true',
      '-o',str(target(m)),str(file(m,'.lean'))]
    for name,cwd,c in [('compiler',here/'src',cmd),('kernel',obj,['leanchecker','-v',m])]:
        path=logs/(m+'.'+name+'.txt')
        with path.open('w') as log:
            print(' '.join(c).replace(str(work),'WORK'),file=log,flush=True)
            p=subprocess.run(c,env=env,cwd=cwd,stdout=log,stderr=subprocess.STDOUT)
            print(name,'exit',p.returncode,file=log)
            p.check_returncode()
        if name=='kernel':assert 'replaying '+m in path.read_text()
    print('PASS',m,flush=True)
waiting=list(mods)
active={}
with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
    while waiting or active:
        for m in waiting[:]:
            if len(active)>=args.jobs:break
            if any(d in waiting or d in active for d in deps[m]):continue
            waiting.remove(m)
            active[m]=pool.submit(check,m)
        assert active
        concurrent.futures.wait(active.values(),return_when=concurrent.futures.FIRST_COMPLETED)
        for m,p in list(active.items()):
            if p.done():p.result();del active[m]
text=(logs/'IU11121ProductAudit.compiler.txt').read_text()
ax={}
for m in (here/'named.txt').read_text().splitlines():
    match=re.search(r"'"+re.escape(m)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",text)
    assert match,m
    v=re.sub(r'\.\{[^}]*\}','',match.group(1) or '').strip()
    a=[] if not v else [t.strip() for t in v.split(',')]
    assert set(a)<=set(['propext','Classical.choice','Quot.sound']),(m,a)
    ax[m]=a
(logs/'axioms.json').write_text(json.dumps(ax,indent=2)+'\n')
with (logs/'build-order.tsv').open('w') as f:
    for m in order:print(m,sha(source(m)),sha(target(m)),sep='\t',file=f)
diffs=[m for m in old if old[m][1]!=sha(target(m))]
(logs/'base-check.txt').write_text('Inherited source hashes checked: '+str(len(old))+
    '\nDifferences versus original olean hashes: '+str(diffs)+'\n')
used=set()
def visit(m):
    if m in used:return
    used.add(m)
    for d in deps[m]:
        if d in deps:visit(d)
visit(mods[-1])
assert set(mods)<=used
with (logs/'providers-in-order.tsv').open('w') as f:
    for m in order:
        src=where.get(m,('base/prior/required/' if m in base else 'base/prior/src/' if m in stages else 'base/src/' if m in prev else 'src/')+m+'.lean')
        print(m,src,sha(source(m)),sha(target(m)),int(m in used),sep='\t',file=f)
(logs/'scope.txt').write_text(f'{len(order)} unique modules in provider environment, {len(used)} in exact transitive closure\n'+
    'Outside closure: '+', '.join(m for m in order if m not in used)+'\n')
with (logs/'identity.tsv').open('w') as f:
    for m in order:
        data=source(m).read_bytes()
        git=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        print(m,len(data),git,sha(source(m)),sha(target(m)),int(m in used),sep='\t',file=f)
assert not diffs
assert len(used)==105+len(mods),len(used)
print(len(external),'additional published,',len(stages),'previous forcing,',len(public),'published and',len(base),'prior dependencies,',len(mods),'fresh modules,',len(ax),'named axiom checks')

