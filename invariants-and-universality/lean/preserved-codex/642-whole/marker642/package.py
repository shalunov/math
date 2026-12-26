from pathlib import Path
import csv, hashlib, zipfile,os
W=Path('/workspace'); F=W/'marker642'; R=F/'receipts'
T=W/'internal642'; C=W/'cm642/release'
def rows(f):
    with f.open() as s:return list(csv.DictReader(s,delimiter='\t'))
def sha(b):return hashlib.sha256(b).hexdigest()
def put(name,v):
    assert name not in data and not name.startswith('/') and '..' not in Path(name).parts
    assert Path(name).suffix not in ['.zip','.olean','.ilean','.so','.o','.pyc','.dev']
    data[name]=v
def add(f):put(str(f.relative_to(W)),f.read_bytes())
data={}
put('README.md',(F/'README.md').read_bytes())
for folder in [R,T/'final/receipts',C/'receipts']:
    for f in sorted(folder.rglob('*')):
        if f.is_file():add(f)
for f in sorted((T/'log').glob('*.compile.*'))+sorted((T/'log').glob('joint.*')):add(f)
for x in ['env.sh','deps.sh','source-order.tsv','final/SCOPE.md','final/build.sh','final/env.sh','final/audit.sh','final/verify.py']:add(T/x)
for x in ['SCOPE.md','env.sh','verify.py','SHA256SUMS']:add(C/x)
for x in ['env.sh','build.sh','audit.sh','verify.py','package.py']:add(F/x)
add(W/'math/invariants-and-universality/lean/verified/post-halfway-ideal-choice-order.tsv')
inputs={x['module']:x for x in rows(R/'resolved.tsv')}
sources=rows(R/'source-order.tsv')
for x in sources:
    src=(W/inputs[x['module']]['source']).read_bytes()
    assert sha(src)==x['source_sha256'] and len(src)==int(x['bytes'])
    put(x['archive_member'],src)
assert len(sources)==327==sum(n.endswith('.lean') for n in data)
for line in (C/'SHA256SUMS').read_text().splitlines():
    h,n=line.split('  ',1)
    assert sha(data['cm642/release/'+n])==h,n
for name,b in data.items():
    if name=="marker642/package.py":continue
    assert not any(s in b for s in [b'X-Amz-Signature=',b'Authorization: Bearer ',b'BEGIN OPENSSH PRIVATE KEY',b'BEGIN RSA PRIVATE KEY']),name
sums=''.join(sha(v)+'  '+n+'\n' for n,v in sorted(data.items())).encode()
put('SHA256SUMS',sums)
out=F/'IU642Printed-source-receipts.zip'
os.umask(0o077)
with zipfile.ZipFile(out,'x') as z:
    for n,b in data.items():
        i=zipfile.ZipInfo(n,(2026,1,1,0,0,0))
        i.external_attr=0o600<<16
        z.writestr(i,b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(out,'r') as z:
    assert z.testzip() is None and z.namelist()==list(data)
    assert all(z.read(n)==b for n,b in data.items())
    for line in z.read('SHA256SUMS').decode().splitlines():
        h,n=line.split('  ',1)
        assert sha(z.read(n))==h
print(len(data),'members, SHA256SUMS',sha(sums))
print('Lean source total',sum(len(b) for n,b in data.items() if n.endswith('.lean')))
print('new Lean source total',sum(len(b) for n,b in data.items() if n.startswith('marker642/src/')))
print(out.name,out.stat().st_size,sha(out.read_bytes()))
