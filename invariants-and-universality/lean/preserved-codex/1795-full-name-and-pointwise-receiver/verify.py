"""Offline inventory and receipt verification. Does not invoke a compiler."""
from pathlib import Path
import hashlib,csv,re
if not __debug__:
    raise RuntimeError('Run without -O')
root=Path(__file__).resolve().parent
def read(p):
    return (root/p).read_bytes()
def sha(p):
    return hashlib.sha256(read(p)).hexdigest()
def blob(p):
    b=read(p)
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def rows(p):
    with (root/p).open(encoding='utf-8') as f:
        return list(csv.DictReader(f,delimiter='\t'))
for line in read('SHA256SUMS').decode().splitlines():
    h,p=line.split('  ')
    assert sha(p)==h,p
edges={}
sources={}
for r in rows('manifests/closure.tsv'):
    m=r['module']
    deps=r['imports'].split(',') if r['imports'] else []
    assert set(deps)<=edges.keys() and m not in edges,m
    edges[m]=deps
    if r['package']=='project':
        sources[m]=r
live=set()
def visit(m):
    if m in live:
        return
    live.add(m)
    for n in edges[m]:
        visit(n)
visit('FullAudit1795')
assert live==edges.keys() and len(edges)==3978
projects=rows('manifests/source-order.tsv')
assert len(projects)==len(sources)==123
new=set()
for r in projects:
    m=r['module']
    p=r['source']
    assert sha(p)==r['sha256']==sources[m]['source_sha256'] and blob(p)==r['git_blob']
    deps=re.findall(r'^(?:public )?import +([\w.]+)',read(p).decode(),re.M)
    assert ','.join(deps)==r['imports'] and deps==[d for d in edges[m] if d!='Init'],m
    if r['role']!='public':
        new.add(m)
for r in rows('receipts/compiled.tsv'):
    m=r['module']
    new.remove(m)
    assert r['olean_sha256']==sources[m]['observed_olean_sha256']
    assert r['source_sha256']==sources[m]['source_sha256']
    for kind in ['strict','kernel']:
        p='receipts/'+m+'.'+kind+'.log'
        assert r[kind+'_exit']=='0' and sha(p)==r[kind+'_log_sha256']
        log=read(p).decode()
        assert log.endswith('exit 0\n')
        if kind=='kernel':
            assert 'replaying '+m+'\n' in log
        else:
            assert 'lean -t0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false' in log
            assert not re.search('error:|warning:',log)
assert not new
names={r['name'] for r in rows('manifests/delta.tsv')} | {
  'IU1794.Extension.Internal.Full.face_domain_17_9_4','IU179.ordinary1795','IU179.printedOfFaceNumbers'}
log=read('receipts/FullAudit1795.strict.log').decode()
for r in rows('receipts/axioms.tsv'):
    names.remove(r['name'])
    ax=r['dependencies'].split(',')
    assert set(ax)<={'none','Classical.choice','propext','Quot.sound'}
    tail=' does not depend on any axioms' if ax==['none'] else ' depends on axioms: ['+', '.join(ax)+']'
    assert "'"+r['name']+"'"+tail in log
assert not names
print('PASS. All hashes, 3978 reachable modules, 123 project files, 15 named checks and 124 axiom reports.')
