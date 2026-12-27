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
assert len(order)==7
measured=list(csv.reader(open('logs/inventory.tsv'),delimiter='\t'))
closure=rows('closure.tsv')
assert len(closure)==len(measured)==3747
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
visit('IU1772TagProduct')
assert required==seen.keys()
old={r['module']:r for r in rows('predecessor.tsv')}
assert len(old)==363 and set(old)<=required
for n,row in old.items():
    assert seen[n]==row,n
assert sha(P('predecessor.tsv').read_bytes())=='a7e2e448f81073472495d5e3c5cb3f2ca50c617d3bc25f48d3324d97e26840dd'
assert seen['IU1772SignedPrefix']['revision']=='bfc144638a0eadf2e2deeb583d5885e1dcbe5ed0'
assert seen['IU1772SignedPrefix']['sha256']=='091c80a3efa30b23ed2990670032c4fd2e5f065c372bec1072c723d71607e713'
assert seen['IU1772SignedPrefix']['git_blob']=='4b020547eae9571cc19e5cedc3a81f5f7a26aece'
assert len(rows('nominal.tsv'))==370
assert [r for r in closure if r['module'] in old]==rows('predecessor.tsv')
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
assert rep[-1]=='OK 7 project modules, 45 declarations, 34 theorems. No project axioms. Generated recursion helpers excluded 0.'
assert [x[10:] for x in rep if x.startswith('KERNEL OK ')]==text('selected').splitlines()
assert 'replaying IU1772TagProduct' in text('logs/leanchecker.txt')
thms=set()
count=0
for line in text('logs/axioms.txt').splitlines():
    if line.startswith(('theorem\t','other\t')):
        k,m,n,axs=line.split('\t')
        assert m in order and axs.startswith('#[') and axs.endswith(']')
        assert set(axs[2:-1].split(', '))<={'','propext','Classical.choice','Quot.sound'}
        if k=='theorem':thms.add(n)
        count+=1
assert len(thms)==34 and count==45 and thms<=set(text('selected').splitlines())
assert len(set(text('selected').splitlines()))==42
for n in ['Inputs.marked_union','marked_product']:
    name='MixedBV.Ground.Relative.Native.Signed.'+n
    assert name in thms
    assert name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in text('logs/endpoint.txt')
assert 'MixedBV.Ground.Relative.Native.Signed.marked_product' in text('logs/endpoint.txt')
assert 'PASS 3747 ordered reachable Lean sources' in text('logs/closure.txt')
assert len(set(order))==7 and set(order).isdisjoint(old)
assert text('base')=='IU1772SignedPrefix\n'
assert all(n+'.lean' in allfiles for n in order)
print('PASS',len(allfiles),'files, 3747 reachable modules, 7 strict sources, 45 replayed declarations, 34 named theorems, 8 additional named definitions and complete axiom audit')
