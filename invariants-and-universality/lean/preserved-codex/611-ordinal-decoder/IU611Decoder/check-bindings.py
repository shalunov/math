import sys, hashlib, subprocess, csv
from pathlib import Path
base, bo, inner, io, po = map(Path, sys.argv[1:])
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
    return subprocess.check_output(['git','hash-object',str(p)],text=True).strip()
def bind(t,s,o,n):
    lines=t.read_text().splitlines()[1:]
    assert len(lines)==n
    out={}
    for line in lines:
        m,a,b=line.split()
        assert m not in out
        assert sha(s/(m+'.lean'))==a,(s,m)
        assert sha(o/(m+'.olean'))==b,(o,m)
        print(m,a,b)
        out[m]=(a,b)
    return out
assert sha(base/'Manifest.sha256')=='81d476b56f8d54ae8974aa34e96ae4c154ccabfc6261a8c875138d72e8f91782'
assert sha(inner/'Manifest.sha256')=='cc49439b3a5ac7d505d19250dcbbefe14ca586bbdae9c26e3d2694c5014106ac'
b=bind(base/'original/bindings.tsv',base/'src',bo,33)
i=bind(inner/'original/bindings.tsv',inner/'src',io,47)
p=bind(Path('PublicBindings.tsv'),Path('public'),po,14)
assert not (b.keys() & i.keys() | b.keys() & p.keys() | i.keys() & p.keys())
assert blob('PUBLIC-ORDER.tsv')=='bc81a43fb9847a4e51bc5f251c22453e1099659f'
for row in csv.DictReader(open('PUBLIC-ORDER.tsv'),delimiter='\t'):
    m=row['module']
    src=(base/'src' if m in b else Path('public'))/(m+'.lean')
    assert blob(src)==row['git_blob'],m
    a,h=(b|p)[m]
    assert a==row['source_sha256']
    assert not row['reused_object_sha256'] or h==row['reused_object_sha256'],m
pins=Path('Public.pins').read_text().splitlines()
assert len(pins)==14
assert set(p)==set(Path('Public.txt').read_text().splitlines())=={x.split()[0] for x in pins}
for line in pins:
    m,commit,h,path=line.split()
    assert blob(Path('public')/(m+'.lean'))==h
    print('verified source',m,commit,h,path)
print('Verified 80 frozen bindings and 14 public dependency bindings.')
