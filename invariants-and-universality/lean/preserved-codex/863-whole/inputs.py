"""Check all 107 frozen source/object pairs read-only. No network or build."""
from pathlib import Path
from hashlib import sha1, sha256
import csv, re

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def blob(p):
    b = p.read_bytes()
    return sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def imports(p):
    return [n for line in p.read_text().splitlines()
            if line.startswith('import ') for n in line.split()[1:]]

def verify(p, expected):
    if digest(p) != expected:
        raise ValueError('identity mismatch '+str(p))
    print(expected, p)

if not __debug__:
    raise ValueError("verification requires assertions enabled")

seen = set()
records = []
for layer, length, sha in [
    ('extension', 75, 'd630b3713459677aed56f033bd758d1e146d5ef3638b82b19b34f2f21d0b92cf'),
    ('second', 107, '1a0169f77b2885efd4a69b1a948d318beea88758ad301004148fd6ec22265af6')]:
    path = Path('..', layer, 'order.tsv')
    verify(path, sha)
    for row in csv.DictReader(path.open(), delimiter='\t'):
        n = row['module']
        p = Path('..', row['archive_source'])
        q = p.with_suffix('.olean') if p.parent.name != 'src' else p.parent.parent / 'obj' / (n+'.olean')
        verify(p, row['source_sha256'])
        verify(q, row['object_sha256'])
        assert n == p.stem and n not in seen and blob(p) == row['git_blob'], n
        assert imports(p) == list(filter(None,row['imports'].split(','))), n
        assert set(imports(p)) <= seen | {'Lean'}, n
        assert not Path('obj',n+'.olean').exists(), n
        seen.add(n)
        records.append(row)
    assert len(seen) == length, layer
assert records[-2]['git_blob'] == '4963bf28f5fe80496a1cefb259319db7da6dc2ff'
assert records[-1]['git_blob'] == '00dcbaf52f592dd2172b61f3676b827ce99d7a5b'
with Path('frozen.tsv').open() as out:
    manifest = list(csv.DictReader(out,delimiter='\t'))
assert len(manifest) == 107
for actual, rec in zip(manifest,records):
    assert all(actual[k] == v for k,v in rec.items() if k != 'public_path')
print('107 frozen bindings verified')
prev = 'IU863Excess'
for n in Path('modules.txt').read_text().splitlines():
    p = Path('src',n+'.lean')
    assert n not in seen and imports(p) == [prev]
    assert not re.search(r'\b(axiom|sorry|admit|unsafe|native_decide)\b',p.read_text())
    print(n,blob(p),digest(p),prev,sep='\t')
    prev = n
    seen.add(n)
assert len(seen) == 131 and prev == 'IU863InverseComplete'
print('24 new source units in order from IU863Excess')
