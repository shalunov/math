"""Read-only identity check of the exact retained inputs. No external calls."""
import csv
import hashlib
import re
from pathlib import Path


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def blob(p):
    b = p.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()


def verify(p, sha):
    if digest(p) != sha:
        raise ValueError('wrong identity ' + str(p))
    print(sha, p)


def imports(p):
    return [name for line in p.read_text().splitlines() if line.startswith('import ')
            for name in line.split()[1:]]


verify(Path('../extension/order.tsv'), 'd630b3713459677aed56f033bd758d1e146d5ef3638b82b19b34f2f21d0b92cf')
verify(Path('../extension/logs/inputs.log'), 'fbecee463a0f9696458539643a6b600ca712752b331c33e2fd05602b7e709ec5')
verify(Path('../extension/logs/strict.log'), '87d7ac4b84599b740d3f0b8a4e1b9bfd53292226a8aeeced0c7b7cee9d8e5ddd')
verify(Path('../extension/logs/kernel.log'), '74f980eb6b8688455e8e1066d91ca04390ff8099b1ec6975c58706341c5440a4')
verify(Path('../extension/logs/audit.log'), '5bf427084d05fbc1d505751c9ea6e3d0e07019b46f2655cdba4e72a40b9d9e78')
verify(Path('logs/telescopes.log'), '6a0e32322de919b9aa22ec7d294dce739c7a59c9a30d7f5ad2c96e34f32ddab1')
seen=set()
for row in csv.DictReader(open('../extension/order.tsv'), delimiter='\t'):
    p = Path('..',row['archive_source'])
    n = row['module']
    q = p.with_suffix('.olean') if p.parent.name != 'src' else p.parent.parent / 'obj' / (n+'.olean')
    verify(p,row['source_sha256'])
    verify(q,row['object_sha256'])
    assert p.stem == n and n not in seen and blob(p) == row['git_blob'], n
    assert set(imports(p)) <= seen | {'Lean'} and ','.join(imports(p)) == row['imports'], n
    assert not Path('obj',n+'.olean').exists(), 'shadowed old module '+n
    seen.add(n)
assert len(seen) == 75 and 'IU863Borel' in seen
prev='IU863Borel'
for n in Path('modules.txt').read_text().splitlines():
    p=Path('src',n+'.lean')
    assert n not in seen and imports(p)==[prev]
    assert not re.search(r'\b(axiom|sorry|admit|unsafe|native_decide)\b',p.read_text())
    print(n,blob(p),digest(p),prev,sep='\t')
    seen.add(n)
    prev=n
assert len(seen)==107 and prev=='IU863Excess'
print('75 frozen source, import, and object identities verified')
print('32 new source units under second/src, single chain from IU863Borel')

