"""Check local identities. No builds or network access."""
from pathlib import Path
import hashlib, csv, re

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
    s = p.read_bytes()
    return hashlib.sha1(b'blob '+str(len(s)).encode()+b'\x00'+s).hexdigest()
def imports(p):
    return [n for line in p.read_text().splitlines() if line.startswith("import ")
            for n in line.split()[1:]]
def read_tsv(p):
    return csv.reader(open(p), delimiter="\t")
def match(p, expected):
    if digest(p) != expected:
        raise ValueError(str(p)+' hash mismatch')
    print(digest(p), ' ', p, sep='')
receipts = {row['module']:row for row in csv.DictReader(open('pins/821-receipt.tsv'),delimiter='\t')}
strict = Path('../logs/strict.log').read_text()
seen=set()
for n, path, oid, sha, edges in read_tsv('closure.tsv'):
    base = Path('public') if Path('public',n+'.lean').exists() else Path('../deps')
    p = base/(n+'.lean')
    r = receipts[n]
    assert r['git_blob'] == oid == blob(p) and r['source_sha256']==sha , (n,oid,r['git_blob'])
    assert path in (r["path"],"invariants-and-universality/lean/preserved-codex/821/"+r["path"])
    assert n not in seen and set(imports(p)) <= seen | {"Lean"}, (n,imports(p))
    assert ','.join(imports(p)) == edges, (n,imports(p),edges)
    match(p,sha)
    match(p.with_suffix('.olean'),r['object_sha256'])
    seen.add(n)
assert len(seen)==58
for n, path, oid, edges in read_tsv('pins/retained.tsv'):
    p = Path('../src',n+'.lean')
    assert oid == blob(p) and n not in seen and set(imports(p)) <= seen | {"Lean"}
    assert ','.join(imports(p)) == edges, (n,imports(p),edges)
    for q in [p,Path('../obj',n+'.olean')]:
        match(q,re.search(r'^([a-f0-9]{64})  '+re.escape(str(q)[3:])+r'$',strict,re.M)[1])
    seen.add(n)
assert len(seen)==68
for n in Path('modules.txt').read_text().splitlines():
    p=Path('src',n+'.lean')
    assert n not in seen and set(imports(p)) <= seen | {"Lean"}
    seen.add(n)
    print(n,blob(p),digest(p),','.join(imports(p)),sep='\t')
assert len(seen)==75
print('58 exact public dependencies, 10 retained modules, 7 new modules')
