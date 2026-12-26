"""Verify the exact public source and required warm compiled imports without rebuilding them."""
import csv, hashlib, json, os, sys
from pathlib import Path
if not __debug__: raise ValueError('enable assertions')
def sha(d): return hashlib.sha256(d).hexdigest()
def blob(d): return hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()
def check(d,row):
    assert sha(d)==row['sha256'] and blob(d)==row['git_blob'],row['module']
ml=Path(sys.argv[1])
roots=list(map(Path,os.environ['LEAN_PATH'].split(os.pathsep)))
repos=list(map(Path,sys.argv[2:]))
pinned=list(csv.DictReader(open('inherited.tsv'),delimiter='\t'))
assert len(pinned)==len({x['module'] for x in pinned})==312
assert [x['rev'] for x in json.load(open('lake-manifest.json'))['packages'] if x['name']=='mathlib']==['56a005855ea17e0b0958f73ec801ae140b0a1679']
assert blob(Path('flatten.py').read_bytes())=='c361e75e8824f7a638a8a567b95a38d500c1fb38'
for x in pinned:
    n=x['module']
    rel=Path(n.replace('.','/')+'.lean')
    assert any((r/rel.with_suffix('.olean')).is_file() for r in roots),n
    if x['path']=='generated-by-flatten.py':
        assert n in ['Mathlib.SetTheory.ZFC.Basic','Mathlib.SetTheory.ZFC.Rank']
        s=(ml/rel).read_text()
        data=s.replace('\nmodule\n','\n\n').replace('public import ','import ').replace('@[expose] public section','').replace('import Mathlib.SetTheory.ZFC.PSet\n','import ActualSecondSignedDTwo\n').encode()
    else:
        matches=[r/x['path'] for r in repos]+[r/rel for r in roots+repos]
        src=next((a for a in matches if a.is_file()),None)
        assert src is not None,n
        data=src.read_bytes()
    check(data,x)
    if n=='ActualSecondSignedDTwo':
        ps=(ml/'Mathlib/SetTheory/ZFC/PSet.lean').read_bytes().splitlines(keepends=True)
        assert data.splitlines(keepends=True)[4785:5175]==ps[36:426]
print('PASS 312 inherited sources and compiled import paths, including two staged ZFC modules')
