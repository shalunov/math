"""Verify local source and receipt bytes without invoking Lean or making network requests."""
import csv, io, hashlib
from pathlib import Path
from collections import Counter
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest()
if __name__ == '__main__':
    d = Path(__file__).resolve().parent
    files = {str(f.relative_to(d)): f.read_bytes() for f in d.rglob('*') if f.is_file()}
assert __debug__, "Run without Python -O."
def read(n): return files[n].decode()
def rows(n): return list(csv.DictReader(io.StringIO(read('final/' + n + '.tsv')),delimiter='\t'))
digests = dict(line.split('  ',1)[::-1] for line in read('SHA256SUMS').splitlines())
assert set(digests) == set(files)-{'SHA256SUMS'}
for path,h in digests.items(): assert sha(files[path]) == h,path
pins = {r['package']:r['revision'] for r in rows('pins')}
assert pins == dict(lean4='eb6cafb7290e8bd5f2937522d8d804f58f02bafc',
    mathlib='56a005855ea17e0b0958f73ec801ae140b0a1679',
    manuscript='6fcbf322f7427c66d562949b1380a8b2cf5c36c9',book='20ba16cae93478f347fd2330900ad6e127cbdc76')
for k in ('lean4','mathlib'): assert pins[k] in read('final/toolchain.log')
public = {r['path']:r for r in rows('public')}
assert public['invariants-and-universality/Source/InvariantChoice.tex']['git_blob']=='2cc034353cd9a50c6549fd7924becdadce71f143'
graph = rows('dependencies')
assert Counter(r['package'] for r in graph)==dict(lean4=2374,book=124,local=41)
headers=read('final/headers.tsv').splitlines()
checks=rows('checks')
assert len(headers)==len(graph)
assert [r['module'] for r in graph if r['package']!='lean4']==[r['module'] for r in checks]
idx={}; projects={}
for order,(line,r) in enumerate(zip(headers,graph),1):
    m,ins=line.split('\t')
    direct=list(dict.fromkeys(t for t in ins.split(',') if t))
    assert int(r['order'])==order and r['module']==m and m not in idx
    assert ','.join(str(idx[t]) for t in direct)==r['direct_import_rows']
    idx[m]=order
    if r['package']=='lean4': continue
    c=checks[len(projects)]
    assert c['order']==r['order'] and c['source']==r['path'] and c['source_sha256']==r['sha256']
    assert ','.join(t for t in direct if t in projects)==c['direct_project_imports']
    projects[m]=c
    if r['package']=='book':
        assert c['role']=='frozen' and public[c['source']]['git_blob']==c['source_git_blob']
        for name in ['source','receipt','kernel']:
            if c[name]:
                p=public[c[name]]
                assert p['revision']==pins['book'] and p['sha256']==c[name+'_sha256']
        continue
    assert c['role']=='new' and c['source']=='src/'+m+'.lean'
    assert files[c['source']].startswith(('import '+direct[-1]+'\n').encode())
    assert blob(files[c['source']])==c['source_git_blob']
    for k in ['source','receipt','kernel']: assert digests[c[k]]==c[k+'_sha256']
    for k in ['receipt','kernel']:
        log=read(c[k])
        assert log.endswith('exit 0\n') and c['source_sha256'] in log
    assert 'lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o ' in read(c['receipt'])
    assert c['object_sha256'] in read(c['kernel']) and 'replaying '+m+'\n' in read(c['kernel'])
assert idx['IU8101CategoryDetection']==2539
new={r['module'] for r in checks if r['role']=='new'}
assert len(new)==41
assert [r['module'] for r in rows('new-sources')]==[r['module'] for r in checks if r['role']=='new']
for r in rows('new-sources'): assert all(projects[r['module']][k]==v for k,v in r.items())
for n in ['Imports','Axioms','ChoiceFootprint','Kernel']:
    lg=read('final/'+n+'.log')
    name='final/headers.tsv' if n=='Imports' else 'final/'+n+'.raw'
    assert lg.endswith('exit 0\n') and digests[name] in lg and digests['audit/'+n+'.lean'] in lg
    assert '--trust=0 -DautoImplicit=false -DwarningAsError=true' in lg
    for m in new: assert projects[m]['object_sha256'] in lg
theorems=set()
for line in read('final/Kernel.raw').splitlines():
    ok,m,h=line.split('\t')
    assert ok=='PASS' and m in new
    theorems.add((m,h))
assert len(theorems)==288
axioms=set()
direct=set()
for line in read('final/Axioms.raw').splitlines():
    if line.startswith('checked\t'):
        _,m,h,axes=line.split('\t')
        assert m in new and set(axes.split(',')) <= {'','propext','Classical.choice','Quot.sound'}
        axioms.add((m,h))
    if line.startswith('direct\t'): direct.add(line.split('\t')[1])
assert len(axioms)==438 and theorems<=axioms and direct=={h for m,h in axioms}
endpoint='IU8101.FO.Category.category_finite_detection'
assert ('IU8101CategoryDetection',endpoint) in theorems
choice=read('final/ChoiceFootprint.raw').splitlines()
assert len(choice)==5 and all('unrestricted DC absent' in row for row in choice)
assert choice[-1].startswith('PASS '+endpoint+' 1922 ') and choice[-1].endswith('ad_choice=true, IU821FO.real_choice=true')
print('Verified',len(digests),'member hashes,',len(idx),'module headers,',len(new),'new source and object receipts,',len(theorems),'named kernel passes,',len(axioms),'axiom records.')
print('Endpoint',endpoint)
targets=rows('targets')
assert len(targets)==35 and targets[-1]['head']==endpoint
for t in targets:
    m=t['module']
    assert t['source_sha256']==projects[m]['source_sha256']
    line=read(t['source']).splitlines()[int(t['source_line'])-1]
    assert line.startswith('theorem ') and t['head'].endswith('.'+line.split()[1])
    k=read('final/Kernel.raw').splitlines()[int(t['kernel_pass_line'])-1]
    a=read('final/Axioms.raw').splitlines()[int(t['axiom_check_line'])-1]
    assert k=='PASS\t'+m+'\t'+t['head'] and a.startswith('checked\t'+m+'\t'+t['head']+'\t')
print('Verified all',len(targets),'target selectors.')
