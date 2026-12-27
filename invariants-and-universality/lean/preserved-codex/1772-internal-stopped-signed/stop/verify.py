"""Offline integrity checks for the original source delta and original receipts."""
import csv,hashlib,re
from pathlib import Path as P
if not __debug__: raise ValueError('turn on assertions')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def text(x):return P(x).read_text()
def rows(x):return list(csv.DictReader(open(x),delimiter='\t'))
def manifest(x):
    res={}
    for line in text(x).splitlines():
        digest,k=line.split('  ',1)
        assert k not in res and sha(P(k).read_bytes())==digest,k
        res[k]=digest
    return res
allfiles=manifest('SHA256SUMS')
binding=manifest('logs/binding.sha256')
receipts=manifest('logs/bound-receipts.sha256')
assert set(binding|receipts)<=set(allfiles)
strict=text('logs/strict.txt')
assert strict.startswith(receipts['logs/binding.sha256'])
order=text('order').splitlines()
assert len(order)==10
measured=list(csv.reader(open('logs/inventory.tsv'),delimiter='\t'))
closure=rows('closure.tsv')
assert len(closure)==len(measured)==3720
seen={}
for r,(n,imports) in zip(closure,measured):
    assert n==r['module'] and n not in seen
    assert r['imports'].split()==list(dict.fromkeys(imports.split()))
    assert set(imports.split())<=seen.keys(),n
    seen[n]=r
required=set()
def visit(n):
    if n in required:return
    for k in seen[n]['imports'].split():visit(k)
    required.add(n)
visit('IU1772AllStopped')
assert required==seen.keys()
old={r['module']:r for f in ['inherited.tsv','relative.tsv'] for r in rows(f)}
assert set(old)-required=={'IU1772Relative'}
assert [r for r in closure if r['module'] in old or r['module'] in order]==rows('nominal.tsv')
for n in set(old)&required:
    assert all(seen[n][k]==old[n][k] for k in ['sha256','git_blob']),n
assert [seen[n] for n in order]==rows('sources.tsv')
for n in order:
    src=P(n+'.lean')
    d=src.read_bytes()
    assert binding[str(src)]==sha(d)==seen[n]['sha256'] and blob(d)==seen[n]['git_blob']
    assert 'lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o '+n+'.olean '+str(src) in strict
    assert sha(d)+'  '+str(src) in strict and 'compiled '+n+' exit 0' in strict
    assert src.name+': OK' in text('logs/recheck.txt')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial)\b',d.decode())
status=text('logs/status.txt').splitlines()
assert status==[k+' PASS exit 0' for k in ['entrypoint','named-replay','axiom-audit','leanchecker']]
rep=text('logs/replay.txt').splitlines()
assert [x.split()[1] for x in rep if x.startswith('OK IU')]==order
assert rep[-1]=='OK 10 project modules, 237 declarations, 149 theorems. No project axioms. Generated recursion helpers excluded 0.'
assert [x[10:] for x in rep if x.startswith('KERNEL OK ')]==text('selected').splitlines()
assert 'replaying IU1772AllStopped' in text('logs/leanchecker.txt')
thms=set()
count=0
for line in text('logs/axioms.txt').splitlines():
    if line.startswith(('theorem\t','other\t')):
        k,m,n,axs=line.split('\t')
        assert m in order and axs.startswith('#[') and axs.endswith(']')
        assert set(axs[2:-1].split(', '))<={'','propext','Classical.choice','Quot.sound'}
        if k=='theorem':thms.add(n)
        count+=1
assert len(thms)==149 and count==237 and thms<=set(text('selected').splitlines())
assert 'MixedBV.Ground.Relative.Native.stopped_product' in thms
assert 'MixedBV.Ground.Relative.Native.stopped_product' in text('logs/endpoint.txt')
print('PASS',len(allfiles),'files, 3720 reachable modules, 10 strict sources, 237 replayed declarations, 149 named theorems, 6 additional named definitions and complete axiom audit')
