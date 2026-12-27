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
assert len(closure)==len(measured)==3767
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
visit('IU1772CoverageProduct')
assert required==seen.keys()
old={r['module']:r for r in rows('predecessor.tsv')}
assert len(old)==370 and set(old)<=required
for n,row in old.items():
    assert seen[n]==row,n
assert sha(P('predecessor.tsv').read_bytes())=='4241aeae14dfe3679c8d1a7a2576ed8cabf3e00f19e9410b25c587ef4fe5870d'
assert seen['IU1772SignedPrefix']['revision']=='4dd5e91cc2a49c602e095014f20376624e161644'
assert seen['IU1772SignedPrefix']['sha256']=='091c80a3efa30b23ed2990670032c4fd2e5f065c372bec1072c723d71607e713'
assert seen['IU1772SignedPrefix']['git_blob']=='4b020547eae9571cc19e5cedc3a81f5f7a26aece'
assert seen['IU1772TagProduct']['sha256']=='2d5b6807bac961f2ec93c5259d8d652ac11eaef394c769ea6a4644d7ca55117b'
assert seen['IU1772TagProduct']['git_blob']=='b32a9a2a81b06e3120b0da7786d80cf30d58d6a5'
assert seen['IU1772TagMap']['git_blob']=='824da7f827ff1488abe89951f2d198444360108a'
assert all(r['revision']=='4dd5e91cc2a49c602e095014f20376624e161644' for r in old.values())
assert len(rows('nominal.tsv'))==390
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
assert rep[-1]=='OK 20 project modules, 330 declarations, 74 theorems. No project axioms. Generated recursion helpers excluded 0.'
assert [x[10:] for x in rep if x.startswith('KERNEL OK ')]==text('selected').splitlines()
assert 'replaying IU1772CoverageProduct' in text('logs/leanchecker.txt')
thms=set()
count=0
for line in text('logs/axioms.txt').splitlines():
    if line.startswith(('theorem\t','other\t')):
        k,m,n,axs=line.split('\t')
        assert m in order and axs.startswith('#[') and axs.endswith(']')
        assert set(axs[2:-1].split(', '))<={'','propext','Classical.choice','Quot.sound'}
        if k=='theorem':thms.add(n)
        count+=1
assert len(thms)==74 and count==330 and thms<=set(text('selected').splitlines())
assert len(set(text('selected').splitlines()))==108
for n in ['Inputs.missed_iff','source_step','old_intersections','source_alternative','source_boundary']:
    name='MixedBV.Ground.Relative.Native.Signed.'+n
    assert name in thms
    assert name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in text('logs/endpoint.txt')
assert 'MixedBV.Ground.Relative.Native.Signed.source_boundary' in text('logs/endpoint.txt')
assert 'PASS 3767 ordered reachable Lean sources' in text('logs/closure.txt')
assert len(set(order))==20 and set(order).isdisjoint(old)
assert text('base')=='IU1772TagProduct\n'
assert all(n+'.lean' in allfiles for n in order)
assert sum(len(re.findall('^theorem ',text(m+'.lean'),re.M)) for m in order)==65
assert sum(len(re.findall('^def ',text(m+'.lean'),re.M)) for m in order)==34
assert all('56a005855ea17e0b0958f73ec801ae140b0a1679'==r['revision'] for r in closure if 'mathlib4' in r['provider'].lower())
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in text('logs/lean-version.txt')
assert 'PASS 3767 ordered reachable Lean sources' in text('logs/closure.txt')
assert all(n in order for n in [r['module'] for r in closure if r['provider']=='delta'])
assert not any(n.endswith(('.olean','.zip')) for n in allfiles)
rechecked=text('logs/leanchecker-imports.txt').splitlines()
assert rechecked[-1]=='leanchecker imports PASS exit 0'
assert sorted(x.split()[1] for x in rechecked if x.startswith('replaying '))==sorted(order[:-1])
for n in order:
    line=next(v for v in strict.splitlines() if v.endswith('  '+n+'.olean'))
    assert line in rechecked
    assert rechecked.count(n+'.lean: OK')==2
assert len(set(allfiles))==len(allfiles)
assert set(manifest('logs/secondary.sha256'))<=set(allfiles)
proof_names=set()
def_names=set()
for n in order:
    prefix='MixedBV.Ground.Relative.Native.Signed.'
    for line in text(n+'.lean').splitlines():
        if line=='namespace Inputs': prefix+='Inputs.'
        if line.startswith('def '):def_names.add(prefix+line.split()[1])
        if line.startswith('theorem '):proof_names.add(prefix+line.split()[1])
assert proof_names<=thms and len(proof_names)==65
assert def_names|thms==set(text('selected').splitlines()) and len(def_names)==34
print('PASS',len(allfiles),'files, 3767 reachable modules, 20 strict sources, 330 replayed declarations, 74 named theorem constants, 34 additional named definitions and complete axiom audit')
