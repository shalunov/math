"""Verify the existing nominal input in place, then build and replay new units only."""
from pathlib import Path as P
import os,sys,re,hashlib,json,subprocess
here=P(__file__).resolve().parent
base=P(sys.argv[1]).resolve()
build=P(sys.argv[2]).resolve()
build.mkdir(parents=True,exist_ok=False)
obj=build/'fresh'
logs=build/'receipts'
obj.mkdir();logs.mkdir()
stock=base/'stock'
path=base/'tool/bin'
env=dict(os.environ,PATH=str(path)+os.pathsep+os.environ['PATH'],LEAN_NUM_THREADS='2')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(p):return hashlib.sha1(b'blob '+str(p.stat().st_size).encode()+b'\0'+p.read_bytes()).hexdigest()
def rows(p):return [i.split('\t') for i in p.read_text().splitlines()]
def unit(m,suffix):return P(m.replace('.','/')+suffix)
ver=subprocess.check_output(['lean','--version'],env=env,text=True)
assert 'Lean (version 4.35.0' in ver and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in ver
assert (stock/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0'
assert sha(stock/'lake-manifest.json')=='6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147'
packages=json.loads((stock/'lake-manifest.json').read_text())['packages']
libs=[p/'.lake/build/lib/lean' for p in [stock]+[stock/'.lake/packages'/i['name'] for i in packages] if (p/'.lake/build/lib/lean').is_dir()]
legacy=[base/p for p in ['sections/donor','pair/verification/fresh','ext/verification/fresh','prod/verification/fresh','join/verification/fresh','join/built','model/verify2/fresh','strict3/delta','audit_public']]
core=base/'tool/lib/lean'
env['LEAN_PATH']=os.pathsep.join(str(p) for p in [obj]+legacy+libs)
(logs/'toolchain.txt').write_text(ver+'Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679\nlake-manifest '+sha(stock/'lake-manifest.json')+'\n'+env['LEAN_PATH']+'\n'+'\n'.join(i['name']+' '+i['rev'] for i in packages)+'\n')
prev=base/'pair/checkpoint'
assert sha(prev/'SHA256SUMS')=='31f2a1432b4991a066647c2698d7d83bea09d9c936e1778eeeaa5decffbafdcc'
assert sha(prev/'receipts/closure.tsv')=='5eba845df1c3c5b3d12f5fe1bc1fb3c38badbc9627d3c11fc3ad2868ac115c8b'
old=rows(prev/'receipts/inherited.tsv')
prevlist=rows(prev/'receipts/closure.tsv')[:-1]
pub=rows(prev/'public-pins.tsv')
for m,k,src,n,h,s,o in prevlist[166:]:
    assert k=='delta'
    old.append([m,n,h,s,o,'1','pair/'+src,'pair/verification/fresh/'+m+'.olean'])
    pub.append([m,'b4cbaabad3b7524b445b698d31cb526039c19b53','invariants-and-universality/lean/preserved-codex/11121-planar-random-pairs/'+src,n,h,s])
for m,rev,src,h,s,o,n in rows(here/'donor.tsv'):
    old.append([m,n,h,s,o,'1','sections/donor/'+m+'.lean','sections/donor/'+m+'.olean'])
    pub.append([m,rev,src,n,h,s])
    prevlist.append([m,'donor',rev+'/'+src,n,h,s,o])
assert [a[:4] for a in old]==[[m,n,h,s] for m,rev,src,n,h,s in pub]
(logs/'public-pins.tsv').write_text(''.join('\t'.join(a)+'\n' for a in pub))
mods=(here/'modules.txt').read_text().splitlines()
allmods=[r[0] for r in old]+mods
assert len(old)==215 and len(set(allmods))==len(allmods)
assert set(mods)==set(p.stem for p in (here/'src').glob('*.lean'))
orig={r[0]:[r[0]]+r[3:]+['1'] for r in prevlist}
assert not set(mods)&set(orig)
hosts={m:rev+'/'+src for m,rev,src,n,h,s in pub}
(logs/'inherited.tsv').write_text(''.join('\t'.join(r)+'\n' for r in old))
sources={}
targets={}
for m,n,h,s,o,flag,src,binname in old:
    assert orig[m]==[m,n,h,s,o,flag] and flag=='1'
    a=base/src;b=base/binname
    assert sha(a)==s and git(a)==h and str(a.stat().st_size)==n and sha(b)==o,m
    sources[m]=a;targets[m]=b
assert git(sources['IU11121InternalProduct'])=='1fb6b68ecd355d2509f9b67d973cf0b190456cec'
assert sha(sources['IU11121InternalProduct'])=='2e77d8851f8cc10b201452914c958848d3d549e25e02709bff70df0ce67f8a3d'
assert git(sources['IU11121Native'])=='49748150525b02e8ceccad5b52ec474c26958a48'
assert git(base/'upstream/Geometry-of-Measure-Extensions.tex')=='da972ca469bce352e9ab5ee6363e88fdb1e833f6'
assert git(sources['IU11121GenuineProduct'])=='8a141bd4bbf86d55953dc3f0b0d6c75cc5934b3a'
assert git(sources['IU11121RealTests'])=='bef7d4e6b18c2db0eaa7fe05f724aa6294eb81a4'
for m in mods:
    sources[m]=here/'src'/unit(m,'.lean')
    targets[m]=obj/unit(m,'.olean')
    assert not re.search(r'(?m)^\s*(axiom|opaque|unsafe|partial|extern)\b|\b(sorry|admit|sorryAx|native_decide|implemented_by)\b|set_option\s+.*\s+false',sources[m].read_text())
dep={}
stockdep={}
for m in allmods:
    def visible(d):
        return [r/unit(d,'.olean') for r in [obj]+legacy+libs+[core] if (r/unit(d,'.olean')).exists()]
    assert visible(m)==([] if m in mods else [targets[m]]),m
    deps=re.findall(r'^(?:public |private )?import (?:all )?([.a-zA-Z0-9_]+)',sources[m].read_text(),re.M)
    dep[m]=deps
    for d in deps:
        if d in allmods:
            assert allmods.index(d)<allmods.index(m),(m,d)
        else:
            hits=visible(d)
            assert d.startswith(('Mathlib.','Init.')) and len(hits)==1 and any(hits[0].is_relative_to(t) for t in libs+[core]),d
            stockdep[d]=sha(hits[0])
indices=json.loads((prev/'receipts/imports.json').read_text())
assert all(dep[m]==indices[m] for m in indices if m in allmods)
used=set()
def visit(m):
    if m in used:return
    used.add(m)
    for d in dep[m]:
        if d in dep:visit(d)
visit(mods[-1])
assert used==set(allmods)
(logs/'imports.json').write_text(json.dumps(dep,indent=2)+'\n')
(logs/'stock-direct.tsv').write_text(''.join(d+'\t'+h+'\n' for d,h in sorted(stockdep.items())))
hashes={m:sha(p) for m,p in sources.items()}
print('Checked 215 inherited source and olean identities. Unique providers and import order confirmed.',flush=True)
for m in mods:
    cmd=['lean','-j1','-t0','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true','-o',str(targets[m]),m+'.lean']
    for mode,cwd,args in [('compiler',here/'src',cmd),('kernel',obj,['leanchecker','-v',m])]:
        log=logs/(m+'.'+mode+'.txt')
        with log.open('w') as out:
            print(' '.join(args),file=out,flush=True)
            p=subprocess.run(args,cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT)
            print(mode,'exit',p.returncode,file=out)
            p.check_returncode()
        if mode=='kernel':assert 'replaying '+m in log.read_text()
        else:assert not re.search(r'(error|warning):',log.read_text())
    print('PASS',m,flush=True)
ax={}
report=(logs/'IU11121SectionsAudit.compiler.txt').read_text()
for m in (here/'named.txt').read_text().splitlines():
    match=re.search(r"'"+re.escape(m)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",report)
    assert match,m
    v=re.sub(r'\.\{[^}]*\}','',match.group(1) or '').strip()
    a=[] if not v else [t.strip() for t in v.split(',')]
    assert set(a)<=set(['propext','Classical.choice','Quot.sound']),(m,a)
    ax[m]=a
assert len(ax)==len((here/'positions.tsv').read_text().splitlines())
(logs/'axioms.json').write_text(json.dumps(ax,indent=2)+'\n')
with (logs/'closure.tsv').open('w') as out:
    for m in allmods:
        src=sources[m];binpath=targets[m]
        assert sha(src)==hashes[m]
        if m in orig:assert sha(binpath)==orig[m][4]
        print(m,'inherited' if m in orig else 'delta',hosts[m] if m in orig else 'src/'+m+'.lean',src.stat().st_size,git(src),sha(src),sha(binpath),sep='\t',file=out)
print('PASS',len(used),'sources,',len(mods),'new modules with compiler and named kernel,',len(ax),'named axiom reports.',flush=True)
