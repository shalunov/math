"""Check order-prefix and input-ledger hashes without invoking Lean."""
from pathlib import Path as P
import hashlib,csv,re
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
inputs=P('run/inputs.sha256').read_bytes()
for line in inputs.decode().splitlines():
    digest,name=line.split('  ')
    assert sha(P(name).read_bytes())==digest,name
order=P('run/source-order.tsv')
lines=order.read_bytes().splitlines(keepends=True)
for i,r in enumerate(csv.DictReader(order.open(),delimiter='\t'),start=1):
    m=r['module']
    source=P(r['path']).read_bytes()
    assert r['git_blob']==blob(source) and r['source_sha256']==sha(source),m
    assert r['imports']==','.join(re.findall(r'^import (\S+)',source.decode(),re.M))
    prefix=sha(b''.join(lines[:i]))
    for kind in ['strict','kernel']:
        s=P('run/receipts/'+m+'.'+kind).read_text().splitlines()
        assert prefix+'  run/source-order.tsv' in s,m
        assert sha(inputs)+'  run/inputs.sha256' in s,m
        assert r['source_sha256']+'  '+r['path'] in s,m
        assert r['olean_sha256']+'  run/objects/'+m+'.olean' in s,m
        if kind=='strict':
            assert 'lean -t0 -j2 -DautoImplicit=false -DwarningAsError=true -R src -o run/objects/'+m+'.olean '+r['path'] in s
        else:
            assert 'leanchecker -v '+m in s and 'replaying '+m in s
print(len(lines)-1,'source and receipt chains verified')
