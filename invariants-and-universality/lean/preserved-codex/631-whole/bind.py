from pathlib import Path
import hashlib, csv, re, os, sys
def git(p):
    b=p.read_bytes()
    return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
seen=set()
paths=[Path(x) for x in os.environ['LEAN_PATH'].split(':') if x]
print('module\tfile\tgit_blob\tsha256\tolean_sha256\trevision\tpath\timports')
for r in csv.DictReader(open('sources.tsv'),delimiter='\t'):
    m=r['module']
    assert m not in seen
    for a in r['imports'].split():
        assert a in seen or a in ['Init','Lean','Mathlib.Basic.ExistsUnique'], (a,m)
    seen.add(m)
    if r['revision']=='new' and len(sys.argv)>1: continue
    p=Path(r['file'])
    assert git(p)==r['git_blob'] and sha(p)==r['sha256'],p
    assert ' '.join(re.findall(r'^(?:public )?import (\S+)',p.read_text(),re.M))==r['imports'],p
    obj=p.with_suffix('.olean')
    assert next(d/obj.name for d in paths if (d/obj.name).is_file()).samefile(obj),obj
    print(m,p,git(p),sha(p),sha(obj),r['revision'],r['path'],r['imports'],sep='\t')
assert 'IU631AProducts' in seen
