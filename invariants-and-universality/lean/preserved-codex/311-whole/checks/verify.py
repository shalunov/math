import csv, hashlib, pathlib, re, sys
from pathlib import Path
PUBLISHED = '6a69d5b640f81795292694f62fde668b5fd3365d'
BASE = 'invariants-and-universality/lean/preserved-codex/311-internal-conditional/'
CH823 = 'c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32'
CH821 = '92b9a32e2e128a06815719ddd8cb05c67257cca6'
def sha(b):
    return hashlib.sha256(b).hexdigest()
def git(b):
    return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
def entries(name):
    return list(csv.DictReader(Path('pins',name+'.tsv').read_text().splitlines(),delimiter='\t'))
assert git(Path('pins/base.tsv').read_bytes())=='90e6665178448c099dc8064d030ef998ad8dd39c'
assert git(Path('pins/least.tsv').read_bytes())=='2ac07628ff27147d8e83d04ed6ba3ef6e1cd8732'
pub={}
for r in entries('base'):
    k=r['module']
    commit=CH821 if k.startswith('J821') else CH823
    if r['origin']=='local':
        path,commit=BASE+r['path'],PUBLISHED
    else:
        path=r['origin']
    pub[k]=(commit,path,r['git_blob'],r['source_sha256'])
for r in entries('upstream'):
    assert r['module'] not in pub
    pub[r['module']]=(PUBLISHED,r['path'],r['git'],r['sha256'])
assert pub['IU311InternalOrdinalOwner'][2]=='8765c6e84e589ade826993e71f0cad0d926dde40'
assert list(pub)==Path('pins/public.txt').read_text().splitlines()
assert len(pub)==134
for r in entries('least'):
    m=r['module']
    assert pub[m][2:]==(r['gitBlob'],r['sha256'])
    assert Path('vendor',m+'.lean').stat().st_size==int(r['bytes'])
    for tag,column in [('kernel','namedKernelSha256'),('fresh','freshSha256'),('strict','strictSha256')]:
        p=Path('upstream',m[5:].lower()+'-'+tag+'.log')
        assert sha(p.read_bytes())==r[column],p
own=Path('pins/modules.txt').read_text().splitlines()
assert len(own)==len(set(own))==11
assert {p.stem for p in Path('vendor').glob('*.lean')}==set(pub)
assert {p.stem for p in Path('src').glob('*.lean')}==set(own)
assert set(own).isdisjoint(pub)
lines=['module\tfile\tbytes\tgitBlob\tsha256\timports\tcommit\tpublicPath']
names=[]
imports={}
for m in list(pub)+own:
    f=Path('vendor' if m in pub else 'src',m+'.lean')
    b=f.read_bytes()
    txt=b.decode()
    deps=re.findall(r'^import (\w+)$',txt,re.M)
    if not deps: deps=["Init"]
    assert all(k in imports or k in ('Init','Lean') for k in deps),m
    imports[m]=deps
    if m in pub:
        commit,path,g,h=pub[m]
        assert g==git(b) and h==sha(b),f
    else:
        commit,path='new','-'
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|opaque|native_decide|implemented_by|extern|sorryAx)\b|set_option (warningAsError|autoImplicit)',txt),m
        names.extend('IU311Internal.'+t for t in re.findall(r'^theorem (\w+)',txt,re.M))
    lines.append('\t'.join([m,str(f),str(len(b)),git(b),sha(b),','.join(deps),commit,path]))
for r in entries('least'):
    assert ','.join(imports[r['module']])==r['directImports']
for r in entries('upstream'):
    assert ','.join(imports[r['module']])==r['imports']
used=set()
def visit(m):
    if m in used or m in ('Lean','Init'): return
    used.add(m)
    for k in imports[m]: visit(k)
visit('IU311Rows')
assert used==set(imports)
assert names==Path('pins/named.txt').read_text().splitlines()
assert len(names)==len(set(names))==78
assert 'IU311Internal.printed_canonical_3_1_1' in names
data='\n'.join(lines)+'\n'
manifest=Path('pins/source-order.tsv')
if sys.argv[1:]==['--record']:
    with manifest.open('x') as f: f.write(data)
assert manifest.read_text()==data
print('PASS DAG',len(pub),'public,',len(own),'new,',len(names),'named theorems, 7 pinned native modules and 21 original receipts')
