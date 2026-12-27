"""Check archive and original receipts offline. No Lean invocation."""
import argparse, csv, hashlib, io, subprocess, zipfile
from pathlib import Path
from collections import Counter

if not __debug__:
    raise SystemExit("Run without -O")
p = argparse.ArgumentParser()
p.add_argument('--zip',type=Path)
p.add_argument('--git-dir')
p.add_argument('--lean-src',type=Path)
a=p.parse_args()
root=Path(__file__).resolve().parent
z=zipfile.ZipFile(a.zip) if a.zip else None
def raw(path):
    return z.read(path) if z else (root/path).read_bytes()
def sha(b):
    return hashlib.sha256(b).hexdigest()
def blob(b):
    return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
def table(name):
    return list(csv.DictReader(io.StringIO(raw(name+'.tsv').decode()),delimiter='\t'))
sums={}
for s in raw('SHA256SUMS').decode().splitlines():
    h,f=s.split('  ',1)
    assert f not in sums and h==sha(raw(f)),f
    sums[f]=h
if z:
    assert z.testzip() is None
    assert sorted(z.namelist())==sorted([*sums,'SHA256SUMS'])
assert not any(f.endswith(('.olean','.ilean','.zip','.pyc','.o')) for f in sums)
for r in table('final/public'):
    if r['archive_path']:
        b=raw(r['archive_path'])
        assert r['sha256']==sha(b) and r['git_blob']==blob(b)
    if a.git_dir:
        b=subprocess.check_output(['git','--git-dir='+a.git_dir,'show',r['revision']+':'+r['public_path']])
        assert r['sha256']==sha(b) and r['git_blob']==blob(b)
assert raw('printed/8.10.1.tex')==b''.join(raw('printed/InvariantChoice.tex').splitlines(True)[1513:1633])
assert blob(raw('printed/InvariantChoice.tex'))=='2cc034353cd9a50c6549fd7924becdadce71f143'
assert blob(raw('public/LN8111Enumeration.lean'))=='c807f548e2c402906f62ca9a269a51e8c00c5e6b'
assert blob(raw('frozen/src/IU8101PointCodes.lean'))=='2e31373c1830dc9afa0d049137807289b2a8f0fe'
assert blob(raw('frozen/src/IU8101ADPrefix.lean'))=='1c815e1f044a5e64d3a4c7d6a0ccccb76f14d4ea'
graph=table('final/dependencies')
hdr=raw('final/final-headers.tsv').decode().splitlines()
assert len(graph)==len(hdr)==2498
idx={}
for j,(r,line) in enumerate(zip(graph,hdr),1):
    m,ds=line.split('\t')
    assert m==r['module'] and r['order']==str(j) and m not in idx
    deps=dict.fromkeys(x for x in ds.split(',') if x)
    assert r['direct_import_rows']==','.join(idx[d]['order'] for d in deps)
    idx[m]=r
    if r['package']!='lean4':
        assert r['sha256']==sums[r['path']]
    elif a.lean_src:
        assert r['sha256']==sha((a.lean_src/r['path'][4:]).read_bytes())
checks=table('final/checks')
frozen={r['module']:r for r in table('frozen/final/checks')}
pub={r['module']:r for r in table('provenance/8111/SOURCE-DELIVERY')}
assert [r['module'] for r in checks]==[r['module'] for r in graph if r['package']!='lean4']
assert Counter(r['role'] for r in checks)=={'missing import':78,'reused import':20,'new':22,'frozen':4}
new={}
for r in checks:
    m=r['module']
    assert r['source']==idx[m]['path'] and r['order']==idx[m]['order']
    assert r['source_sha256']==idx[m]['sha256']==sums[r['source']]
    assert r['source_git_blob']==blob(raw(r['source']))
    assert sums[r['receipt']]==r['receipt_sha256']
    rc=raw(r['receipt']).decode()
    assert rc.endswith('exit 0\n') and '--trust=0' in rc and '-DwarningAsError=true' in rc
    assert r['source_sha256'] in rc
    if m in frozen:
        for k in ['source_sha256','object_sha256','receipt_sha256','kernel_sha256']:
            assert r[k]==frozen[m][k]
    if m in pub:
        assert r['published_object_sha256']==r['object_sha256']==pub[m]['original_olean_sha256']
    if r['role'] in ('frozen','new'):
        assert '-DautoImplicit=false' in rc and r['kernel_sha256']==sums[r['kernel']]
        kr=raw(r['kernel']).decode()
        assert r['source_sha256'] in kr and r['object_sha256'] in kr
        assert kr.endswith('replaying '+m+'\nexit 0\n')
        if r['role']=='new':
            new[m]=r
assert sum(r['module'] in pub for r in checks)==96
assert list(new)==[r['module'] for r in table('final/new-sources')]
for r in table('final/new-sources'):
    assert all(new[r['module']][k]==v for k,v in r.items())
groups=[('',list(new)[:18],'headers.tsv'),('Section',list(new)[18:19],'complete-headers.tsv'),
        ('Boxes',list(new)[19:],'final-headers.tsv')]
def audit(script,out,mods):
    r=raw('final/'+script+'.log').decode()
    assert r.endswith('exit 0\n') and '--trust=0' in r and '-DwarningAsError=true' in r
    assert sums['audit/'+script+'.lean'] in r and sums['final/'+out] in r
    assert all(new[m]['object_sha256'] in r for m in mods)
proofs={};axioms={}
for suffix,mods,header in groups:
    for kind in ['Axioms','Kernel','Imports']:
        s=kind+suffix
        audit(s,header if kind=='Imports' else s+'.raw',mods)
    for l in raw('final/Kernel'+suffix+'.raw').decode().splitlines():
        p,m,n=l.split('\t')
        assert p=='PASS' and m in mods and n not in proofs
        proofs[n]=m
    for l in raw('final/Axioms'+suffix+'.raw').decode().splitlines():
        if l.startswith('checked\t'):
            _,m,n,t=l.split('\t')
            assert m in mods and n not in axioms
            assert set(t.split(','))<={'','propext','Classical.choice','Quot.sound'}
            axioms[n]=(m,t)
assert len(proofs)==244 and len(axioms)==339 and sum(t=='' for _,t in axioms.values())==16
assert all(m==axioms[n][0] for n,m in proofs.items())
for n in ['ad_enumeration','finite_saturation','fixed_tuple_windows','section_table','failure_cylinder','boxes_table']:
    assert 'IU8101.FO.'+n in proofs
assert sum(n.startswith('IU8101.ADSpecialization.') for n in proofs)==19
for script,mods,n in [('ChoiceFootprint',list(new)[:19],4),('FailureFootprint',list(new),1)]:
    audit(script,script+'.raw',mods)
    ls=raw('final/'+script+'.raw').decode().splitlines()
    assert len(ls)==n and all(t.startswith('PASS ') and 'unrestricted DC absent' in t for t in ls)
print('PASS',len(sums),'member digests,',len(graph),'ordered imports,',len(checks),'project receipts, 96 public object digests,',len(new),'new module replays,',len(proofs),'new named kernel proofs,',len(axioms),'new axiom checks, 5 choice dependency scans')
