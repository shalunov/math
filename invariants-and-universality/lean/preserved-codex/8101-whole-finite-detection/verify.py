"""Check archive identities and graph/receipt bindings offline."""
from pathlib import Path
from collections import Counter
import io,csv,hashlib
if not __debug__: raise RuntimeError('Please enable Python assertions.')
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    files={str(p.relative_to(root)):p.read_bytes() for p in root.rglob('*') if p.is_file()}
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
def text(path):return files[path].decode()
def rows(name):return list(csv.DictReader(io.StringIO(text('final/'+name+'.tsv')),delimiter='\t'))
digests={n:h for h,n in (l.split('  ',1) for l in text('SHA256SUMS').splitlines())}
assert set(digests)==set(files)-{'SHA256SUMS'}
for n,h in digests.items():assert sha(files[n])==h,n
source=rows('source-order')
assert Counter(k['role'] for k in source)=={'shared':124,'category':41,'probability-provider':208,'probability':70,'joint':1}
modules={k['module']:k for k in source}
assert len(modules)==444
assert modules['IU8101CategoryDetection']['source_git_blob']=='a1b0e0b2fbd536f1dad91955e843a10081dac611'
assert modules['IU8101PDetection']['source_git_blob']=='9d2aa2b4424ccd3f6913b8d1fc34badfc1c982f0'
pins={r['package']:r['revision'] for r in rows('toolchain-pins')}
assert pins['lean4']=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
assert pins['mathlib']=='56a005855ea17e0b0958f73ec801ae140b0a1679'
for k in ('lean4','mathlib'): assert pins[k] in text('final/toolchain.log')
ordered=rows('dependencies');headers=text('final/headers.tsv').splitlines()
assert len(ordered)==len(headers)
idx={};project=[]
for i,(d,h) in enumerate(zip(ordered,headers),1):
    m,raw=h.split('\t')
    ds=list(dict.fromkeys(n for n in raw.split(',') if n))
    assert m==d['module'] and m not in idx and int(d['order'])==i
    assert d['import_rows']==','.join(str(idx[x]) for x in ds)
    idx[m]=i
    if m not in modules:
        assert d['package'] in pins
        continue
    a=modules[m]
    for k in ('source_path','order','source_sha256','object_sha256'):assert a[k]==d[k]
    assert a['direct_project_imports']==','.join(n for n in ds if n in modules)
    project.append(m)
assert project==list(modules)
assert len(rows('ingress'))==278
for v in rows('ingress'):
    for k in ('source_sha256','object_sha256'):assert modules[v['module']][k]==v[k]
orig={v['original_member']:v for v in rows('original-verification')}
for n,b in [('proof/imports.tsv','2b6390252f882357ec57111bbd5300a1d847c6ef'),
            ('proof/source-order.tsv','14bbb60107eec485413eb4c9dd535e31d3b68afb'),
            ('proof/receipts/IU8101PDetection.kernel.txt','602fa812f1b47d4eea530e230fcdcf490b63a7d7'),
            ('final/Kernel.raw','c958cef79ace95d523f29264e766c5c9f191c50f')]:
    assert orig[n]['original_git_blob']==b
u=modules['IU8101Printed']
assert u['direct_project_imports']=='IU8101CategoryDetection,IU8101PDetection'
assert digests[u['source_path']]==u['source_sha256'] and blob(files[u['source_path']])==u['source_git_blob']
for n in ['strict','leanchecker','Kernel','Support','Expanded','Imports']:
    lg=text('final/'+n+'.log')
    assert '\nexit 0\n' in lg and u['source_sha256'] in lg and u['object_sha256'] in lg
    if n=='leanchecker':assert 'replaying IU8101Printed' in lg
    else:assert '--trust=0' in lg and '-DwarningAsError=true' in lg and '-DautoImplicit=false' in lg
    if n not in ['strict','leanchecker']:
        assert digests['audit/'+n+'.lean'] in lg
        assert digests['final/'+('headers.tsv' if n=='Imports' else n+'.raw')] in lg
endpoint='IU8101.FO.printed_finite_detection_8_10_1'
assert 'PASS\tIU8101Printed\t'+endpoint+'\ttrust=0' in text('final/Kernel.raw')
assert endpoint in text('final/Support.raw') and endpoint in text('final/Expanded.raw')
print('Verified',len(digests),'members,',len(idx),'ordered modules,',len(modules),'project identities and six receipt sets.')
for t in rows('targets'):
    b=files[t['path']]
    assert (sha(b),blob(b),str(len(b)))==(t['sha256'],t['git_blob'],t['bytes'])
assert 'theorem printed_finite_detection_8_10_1' in text(u['source_path']).splitlines()[10]
print('Joint source and named target selectors match.')
