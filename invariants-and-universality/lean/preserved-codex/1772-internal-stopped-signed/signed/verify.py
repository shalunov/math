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
assert len(order)==20
measured=list(csv.reader(open('logs/inventory.tsv'),delimiter='\t'))
closure=rows('closure.tsv')
assert len(closure)==len(measured)==3740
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
visit('IU1772SignedPrefix')
assert required==seen.keys()
old={r['module']:r for r in rows('predecessor.tsv')}
assert len(old)==343 and set(old)<=required
for n,row in old.items():
    assert seen[n]==row,n
arch='a4d91b4d2843c70fe227a9f8b4309d282961f2e699e0e27e12197b3e5f2556ea'
hist=text('predecessor.tsv').replace('\tIU1772AllStopped.zip\t'+arch+'\tIU1772AllStopped/','\tdelta\tthis-package\t')
assert sha(hist.encode())=='7ffeee1d567cb7c86eeeea3ae015b2a0e962aa0a8886be4c04823bca78cac2f6'
assert seen['IU1772AllStopped']['revision']==arch
assert seen['IU1772AllStopped']['sha256']=='4eb5e3b74c24d44fe07c678f7d377b07f81d51930acd0327b77224c43f752afc'
assert seen['IU1772AllStopped']['git_blob']=='c35b60db2c3809f8d44d5a558ebc1a45371c52c2'
assert len(rows('nominal.tsv'))==363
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
assert rep[-1]=='OK 20 project modules, 265 declarations, 149 theorems. No project axioms. Generated recursion helpers excluded 0.'
assert [x[10:] for x in rep if x.startswith('KERNEL OK ')]==text('selected').splitlines()
assert 'replaying IU1772SignedPrefix' in text('logs/leanchecker.txt')
thms=set()
count=0
for line in text('logs/axioms.txt').splitlines():
    if line.startswith(('theorem\t','other\t')):
        k,m,n,axs=line.split('\t')
        assert m in order and axs.startswith('#[') and axs.endswith(']')
        assert set(axs[2:-1].split(', '))<={'','propext','Classical.choice','Quot.sound'}
        if k=='theorem':thms.add(n)
        count+=1
assert len(thms)==149 and count==265 and thms<=set(text('selected').splitlines())
assert len(set(text('selected').splitlines()))==160
assert 'MixedBV.Ground.Relative.Native.Signed.signed_prefix' in thms
assert 'MixedBV.Ground.Relative.Native.Signed.signed_prefix' in text('logs/endpoint.txt')
assert 'PASS 3740 ordered reachable Lean sources' in text('logs/closure.txt')
assert len(set(order))==20 and set(order).isdisjoint(old)
assert text('base')=='IU1772AllStopped\n'
assert all(n+'.lean' in allfiles for n in order)
print('PASS',len(allfiles),'files, 3740 reachable modules, 20 strict sources, 265 replayed declarations, 149 named theorems, 11 additional named definitions and complete axiom audit')
