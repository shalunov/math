"""Read only. Check recorded source, compiler, checker and audit bytes without Lean."""
from pathlib import Path
import csv, hashlib, re

if not __debug__:
    raise RuntimeError('Run with Python assertions enabled')
D = Path(__file__).resolve().parent
def data(f):
    p = D / f
    assert p.is_file() and not p.is_symlink(), f
    return p.read_bytes()
def lines(f):
    return data(f).decode('utf-8').splitlines()
def rows(f):
    return list(csv.DictReader(lines('manifests/' + f + '.tsv'), delimiter='\t'))
def sha(b):
    return hashlib.sha256(b).hexdigest()
def git(b):
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
names = []
for line in lines('SHA256SUMS'):
    h, f = line.split('  ', 1)
    assert not Path(f).is_absolute() and '..' not in Path(f).parts
    assert h == sha(data(f)), f
    names.append(f)
assert len(names) == len(set(names))
assert set(names) == {p.relative_to(D).as_posix() for p in D.rglob('*') if p.is_file()} - {'SHA256SUMS'}
audit = 'AuditOrdinaryFaces1794'
order = lines('order')
assert len(order) == len(set(order)) == 126 and order[-1] == 'IUOrdinaryFaces1794'
mods = order + [audit]
bind = rows('bindings')
assert [r['module'] for r in bind] == mods
providers = rows('closure')
assert len(providers) == 2735 + len(mods)
assert len({r['module'] for r in providers}) == len(providers)
assert [r['module'] for r in providers[2735:]] == mods
assert len(rows('public')) == 100
prior = rows('predecessor')
assert len(prior) == 40
assert prior[-1]['git_blob'] == 'ef48f95a837f439f78ded6437f4d7d96de476d6f'
assert [r['module'] for r in prior] == [r['module'] for r in providers[2695:2735]]
assert all(r['source'] == 'prior@03470e871d145cd943d6c9387418e80f5f266fccab1dd0dab377db4351d4f8ec' for r in providers[2695:2735])
prev = 'IUFullNameProducer1794'
stream = b''
for idx, r in enumerate(bind):
    m = r['module']
    assert r['source'] == 'src/' + m + '.lean'
    b = data(r['source'])
    assert sha(b) == r['sha256'] == providers[2735+idx]['sha256']
    assert r['olean_sha256'] == providers[2735+idx]['olean_sha256']
    assert git(b) == r['git_blob'] and len(b) == int(r['bytes'])
    assert r['strict_status'] == r['named_status'] == '0'
    assert data('verified/'+m+'.kernel') == ('replaying '+m+'\n').encode()
    assert re.findall(r'^import (\S+)$', b.decode(), re.M) == [prev]
    assert prev == r['direct_import']
    assert not re.search(rb'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern)\b', b)
    prev = m
    if m != audit:
        assert data('verified/'+m+'.log') == b''
        stream += b
assert len(stream) == 399181 and sha(stream) == 'cd84d59d2d8e6ee637b997238c1327f70b90c7d22d29a14d62ce4a889a231e80'
assert len(stream+b) == 434604 and sha(stream+b) == '72f46942d411504f73ba40d20ec491577638b6b69c71d6c5b4cb75da6d893333'
log = data('verified/'+audit+'.log').decode()
assert re.findall(r'^module\t(.+)$',log,re.M) == [r['module'] for r in providers[:-1]]
assert not re.search(r'error:|warning:|sorryAx|native_decide',log)
heads = re.findall("^'([^']+)' (?:does not depend on any axioms|depends on axioms:\\s*\\[([^\\]]*)\\])",log,re.M)
ax = rows('axioms')
assert len(heads) == len(ax) == 488
assert [h for h,_ in heads] == re.findall(r'^#print axioms (\S+)$',b.decode(),re.M)
for (name, used), r in zip(heads, ax):
    assert name == r['declaration']
    found = sorted(x.strip() for x in used.split(',') if x.strip())
    assert set(found) <= {'Classical.choice','Quot.sound','propext'}
    assert (','.join(found) or 'none') == r['axioms']
assert heads[-1][0] == 'IU1794.Extension.Internal.Ordinary.Total.missing_face_tables_ordinary_17_9_4'
print('Verified', len(names)+1, 'files,', len(mods), 'modules including audit,', len(ax), 'declarations.')
print('SHA256SUMS', sha(data('SHA256SUMS')))
