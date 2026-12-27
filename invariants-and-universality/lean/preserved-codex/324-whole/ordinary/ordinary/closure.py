"""Verify the one new ordinary module and actual loaded imports in the owner workspace.
No proof compilation or replay occurs in this script.
"""
import collections,csv,hashlib,os,re
from pathlib import Path
root=Path(__file__).resolve().parent.parent
os.chdir(root)
rec=Path('ordinary/receipt')
def sha(p):
    with Path(p).open('rb') as f:
        h=hashlib.sha256()
        for b in iter(lambda:f.read(1048576),b''): h.update(b)
        return h.hexdigest()
def blob(p):
    b=Path(p).read_bytes()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def rows(p):
    with open(p) as f:return list(csv.DictReader(f,delimiter='\t'))
def log(name):
    return (rec/name).read_text()
def TSV(f):
    return csv.writer(f,delimiter='\t',lineterminator='\n')
def hashes(p):
    p=Path(p)
    return [sha(a) if a.exists() else '' for a in [p,p.with_suffix('.olean.private'),p.with_suffix('.olean.server'),p.with_suffix('.ir')]]
assert blob('receipt/Canonical-Equivalences.tex')=='1d028a0c2a0ed9245c28009f3adf898ee71ba9a0'
assert sha('bridge/receipt/closure.tsv')=='4bd6fcbd17ec93092622e9774a0cf8f1c7aeb35f5a66363a161c50dbe2e95873'
assert sha('mathlib/lake-manifest.json')=='6fcb8417bf0d6056cebf3c9f9bacd4569f21f3b9c571c60649150b9118b55147'
assert sha('mathlib.tar.gz')=='0b7e30024f363b0a29af119780d720430aa625bad56897faff91a9fcb9e0bdec'
assert sha('lean-4.35.0-linux/bin/lean')=='bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38'
assert sha('lean-4.35.0-linux/bin/leanchecker')=='12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6'
prev=rows('bridge/receipt/closure.tsv')
meta={r['module']:r for r in rows('bridge/receipt/inputs.tsv')}
old={r['module']:r for r in prev}
new='IU324Ordinary'
proof=Path('ordinary/src/IU324Ordinary.lean')
obj=Path('ordinary/build/IU324Ordinary.olean')
source_hash=sha(proof)
obj_hash=sha(obj)
print('Lean 4.35.0 and stock leanchecker hashes verified')
print('Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 source archive and package manifest verified')
print('Source',source_hash,'Git blob',blob(proof))
print('Object',obj_hash)
for check,aux in [('strict',''),('kernel',''),('axioms','AuditOrdinary'),('expanded','ExpandOrdinary'),('environment','Environment')]:
    t=log(check+'.log')
    assert check+' exit 0' in t and obj_hash in t,check
    if check!='environment': assert source_hash in t
    if check=='kernel':assert 'replaying IU324Ordinary' in t
    else:assert '--trust=0' in t and '-DwarningAsError=true' in t and '-DautoImplicit=false' in t and '-DrelaxedAutoImplicit=false' in t
    assert 'error:' not in t and 'warning:' not in t and 'sorryAx' not in t
    if aux:assert sha('ordinary/src/'+aux+'.lean') in t
t=log('axioms.log')
decls=['IU324.'+('' if k.startswith('printed_') else 'OrdinaryCount.')+k for k in re.findall('^(?:theorem|def) (\\w+)',proof.read_text(),re.M)]
assert len(decls)==30
for k in decls:
    assert "'"+k+"' depends on axioms:" in t or "'"+k+"' does not depend on any axioms" in t,k
for r in re.findall(r'depends on axioms: \[([^]]+)\]',t,re.S):
    assert set(x.strip() for x in r.split(','))<={'propext','Classical.choice','Quot.sound'}
print('New declarations with separate standard-only axiom queries',len(decls))
lines=log('environment.tsv').splitlines()
assert len(lines)==len(old)+1==4862
c=collections.Counter()
seen=set()
pins={
'SharpMultiplicities':('d56750bafa70bf493f4d61a6fda7e36075bd5a04','invariants-and-universality/lean/preserved-codex/324-conditional/src/SharpMultiplicities.lean','d83ed777ce077cd82457d4324fa7f42f9537042c'),
'CanonicalEquivalences':('21b297b0a1a54ae3f0ae92c1385e09e73a115425','invariants-and-universality/lean/preserved-codex/321-scoped/finite/CanonicalEquivalences.lean','6e63b0f42bc9afddbffbb2aefaf56f009c59eca5')}
with (rec/'closure.tsv').open('w') as full,(rec/'project.tsv').open('w') as proj:
    a=TSV(full)
    b=TSV(proj)
    a.writerow(list(prev[0]))
    b.writerow(['order','module','origin','path','sha256','olean_sha256','git_blob','imports','revision_or_retained_package_sha256','repository_path'])
    for idx,line in enumerate(lines,1):
        m,fullpath=line.split('\t')
        assert m not in seen
        p=Path(fullpath).relative_to(root)
        if m==new:
            assert idx==len(lines) and p==obj
            src,origin=proof,'new'
        else:
            r=old[m]
            assert p.as_posix()==r['olean'] and int(r['order'])==idx,m
            src,origin=Path(r['source']),r['origin']
            if origin=='new':origin='retained'
        h=sha(src)
        oh=hashes(p)
        if m!=new:
            assert h==r['source_sha256'],m
            assert oh==[r[k] for k in ['olean_sha256','olean_private_sha256','olean_server_sha256','ir_sha256']],m
        git=''
        if origin in ['new','retained','prior','public']:
            git=blob(src)
            if m!=new:assert git==r['git_blob'],m
            if m in meta:
                rev='1c0e64a049f92c85189bf3eb685820ef40514e41'
                path=meta[m]['path']
                assert git==meta[m]['git_blob']
                if meta[m]['published_sha256']:assert h==meta[m]['published_sha256']
                imp=meta[m]['imports']
            else:
                imp=','.join(re.findall(r'^import (\S+)',src.read_text(),re.M))
                if m in pins:
                    rev,path,g0=pins[m]
                    assert git==g0,m
                elif m==new:rev,path='',''
                else:
                    assert m in ['IU324Comparison','IU324Copy','IU324Prescribed']
                    rev,path='6d22d477a4d0374fd8d307bed173903ee53e0e8e1de98c0fc5cf65edca71cc70',''
            assert all(k in seen for k in imp.split(',') if k in old),m
            b.writerow([idx,m,origin,src,h,oh[0],git,imp,rev,path])
        a.writerow([idx,m,origin,src,h,p,*oh,git])
        c[origin]+=1
        seen.add(m)
assert set(old)|{new}==seen
assert c['new']==1 and c['retained']==3 and c['public']==92 and c['prior']==2
print('All',len(old),'existing source and object rows unchanged, same nominal order')
print('Final environment',len(lines),dict(c))
print('closure.tsv',sha(rec/'closure.tsv'))
print('project.tsv',sha(rec/'project.tsv'))
assert sha('ad/src/IU324Expanded.lean')=='ef69366c83219c1aa918266cad4b505dad14879501133c7d024b26aa9012773e'
assert sha('ad/build/IU324Expanded.olean')=='a8c5747264e0d7fa02002bb3d509c7aad7c1b35f931ddb6edb8d78d7e92056fe'
assert sha('ad/receipt/project.tsv')=='0e326fdbf1fab646e05f0ea0dd286b71f7f38d0aa716b595b9091eeb43480185'
assert sha('ad/receipt/closure.tsv')=='164883ded2d55ed933e646c8023336dc01d734bbdb9b9a85c19b4e91a8ad1ba9'
print('Separate same-model AD terminal source, object, project and closure hashes unchanged. No AD replay.')
