"""Verify the signed rotation delta from its plaintext records. Does not invoke Lean."""
from collections import Counter
from pathlib import Path
import csv
import hashlib
import re

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git(kind, data):
    return hashlib.sha1(kind+b' '+str(len(data)).encode()+b'\0'+data).hexdigest()

def compare_or_record(path, lines):
    data = ('\n'.join(lines)+'\n').encode()
    if path.exists():
        assert data == path.read_bytes(), path
    else:
        path.write_bytes(data)

src = Path('src')
log = Path('receipts')
seq = Path('order').read_text().split()
assert len(seq) == 7 and seq[-1] == 'Audit1077Rotation' and len(set(seq)) == len(seq)
inputs = list(csv.DictReader((log/'inputs.tsv').open(),delimiter='\t'))
prior = {r['module'] for r in inputs}
assert len(inputs) == len(prior) == 175
assert not prior.intersection(seq)
endpoint = next(r for r in inputs if r['module']=='IU1077IncidenceFilling')
assert endpoint['git_blob'] == '4966abc0b3574b56eb46c68aa3d2ac75973ea1b6'
assert endpoint['from'] == '26b19eb483c50838010347936ac2b6745722be99'
assert endpoint['source_sha256'] == 'd6f90d6edc563616c1e5bce045b91f1a1419d47443d3e0f24277bd73c7cc1964'
raw = next(r for r in inputs if r['module']=='IU1077RawTree')
assert raw['git_blob'] == '9197022ca1db3fc141f04dcda8c0b56009325ad6'
assert raw['from'] == 'a943e59dc7aa2f90e70a5ad8408532571a2879a0'
assert raw['source_sha256'] == '15cb5404ce750f615ad0124b82a31338add38bc54b65218b1348bf6385c69429'
assert {'IU1077MarkedFaces','IU1077StemSeams','IU1077SideAddresses','IU1077GluedContraction'} <= prior
bank = next(r for r in inputs if r['module']=='IU1077BankPairing')
assert bank['git_blob'] == '9fe9cf5a340ca594ee3e822429682496a649a7a9'
assert bank['from'] == '93303f5be831315aba7d200b7dada70b03119486'
assert bank['source_sha256'] == 'a27de2f9b23ddb48a70b5ed0b9053894e0b84fde62c3b18953f5d6a27d472a3d'
assert {'IU1077SeamVertices','IU1077SeamWalk','IU1077BankPositions','IU1077BankChords'} <= prior
side = next(r for r in inputs if r['module']=='IU1077SideAddresses')
assert side['git_blob'] == '93dbf34234ee065e333c96477943efaf7db7a4c4'
assert side['from'] == '26b19eb483c50838010347936ac2b6745722be99'
assert side['source_sha256'] == 'd9aaebd2cbd34814852da3430cd70aa8ebc2874f4d19a7bf89f088c4313c0402'
tie = next(r for r in inputs if r['module']=='IU1077TieReadback')
assert tie['git_blob'] == '22be85fa289766d7bc5c7be4c143abffa99b9cfc'
assert tie['from'] == 'e5eb404f040ee6a8883ff0f95e952367827e3f03'
assert tie['source_sha256'] == 'a72511579f9db2523eca328c76cb8a0c3573c83fd52ff9c456eaf0903347dcac'
tiepins = dict(row.split('\t') for row in Path('tie-inputs.tsv').read_text().splitlines()[1:])
assert tiepins['SHA256SUMS'] == 'e4260d0ecf2f6727e4d22eb7ae699048c7b79609c39c20204b789760572787c0'
assert tiepins['tie src Git tree'] == tie['from']
assert tiepins['toolchain.txt'] == sha(Path('toolchain.txt').read_bytes())
assert tiepins['receipts/inputs.tsv'] == sha(b''.join((log/'inputs.tsv').read_bytes().splitlines(True)[:-8]))
frozen = (log/'frozen.log').read_text()
assert 'Inventory SHA256 '+sha((log/'inputs.tsv').read_bytes()) in frozen
assert 'No prior ordered outputs in cached paths' in frozen and frozen.endswith('All 175 frozen objects matched\n')
for row in (tie,bank,side):
    assert 'Nominal source '+' '.join(row[k] for k in ('module','git_blob','source_sha256','olean_sha256')) in frozen
stock = (log/'stock.sha256').read_text()
assert '884748026c0ad75ab2ea9c17b34fc8770472830258b277a20187ab739ba59edf  original-workspace/mathlib/.lake/build/lib/lean/Mathlib/GroupTheory/Perm/Cycle/Basic.olean' in stock
assert '89d67d5d700676963cf28132514991f867299a1004fa22d73ab94d16f964b5bd  original-workspace/mathlib/Mathlib/GroupTheory/Perm/Cycle/Basic.lean' in stock
assert all(line in Path('toolchain.txt').read_text() for line in stock.splitlines()[:5])
source_files = sorted(src.glob('*.lean'))
assert {p.stem for p in source_files} == set(seq)|{'RotationHeads'}
tree = b''
inventory = ['path\tgit_blob\tsha256\tbytes']
for path in source_files:
    b = path.read_bytes()
    blob = git(b'blob',b)
    inventory.append(f'{path}\t{blob}\t{sha(b)}\t{len(b)}')
    tree += b'100644 '+path.name.encode()+b'\0'+bytes.fromhex(blob)
compare_or_record(Path('sources.tsv'),inventory)
print('Source tree',git(b'tree',tree))
heads = (log/'heads.log').read_text()
assert sha((src/'RotationHeads.lean').read_bytes()) in heads and heads.endswith('lean exit=0\n')
audit = (log/'Audit1077Rotation.compile').read_text()
ax = [line.split(' ',3) for line in audit.splitlines() if line.startswith('AXIOMS ')]
closed = [line.split(' ',2)[1:] for line in audit.splitlines() if line.startswith('CLOSED ')]
assert closed == [row[1:3] for row in ax]
by_module = Counter(row[1] for row in ax)
assert set(by_module)==set(seq[:-1])
assert len(ax)==len({r[2] for r in ax})
assert f'Standard axiom audit passed on {len(ax)} declarations across {len(by_module)} modules.' in audit
for _,m,name,values in ax:
    assert set(re.findall(r'[A-Za-z0-9_.]+',values)) <= {'propext','Classical.choice','Quot.sound'}, (m,name,values)
names = re.findall("^'([^']+)' (?:depends on axioms|does not depend on any axioms)",audit,re.M)
targets = re.findall(r'^#print axioms (\S+)',(src/'Audit1077Rotation.lean').read_text(),re.M)
assert names == targets and len(names) == len(set(names)) == 59
assert set(names) <= {r[2] for r in ax}
for n in ('sigma_triangle','sigma_exterior','inverse_triangle','inverse_exterior',
          'triangle_class','triangle_least','exterior_class','exterior_least','exterior_wrap',
          'exterior_singleton','Walk.cyclic_cut','rim_walk','exterior_walk','sigma_endpoints',
          'sigma_joint','rho_joint','rho_tail','faceLabel_exact','zero_perimeter',
          'positive_perimeter','finite_orbits','orbit_eq_iff','tip_orbit','orbit_corner',
          'orbit_tail','orbit_tip','orbit_image','no_side_orbits','empty_contour_orbits',
          'triangle_darts','exterior_darts','rotation_readback'):
    assert 'IU1077.Cap.Development.Incidence.Sewing.Pattern.' + n in names
theorems = [n for m in seq[:-1] for n in re.findall(r'^theorem (\S+)',(src/(m+'.lean')).read_text(),re.M)]
assert ['IU1077.Cap.Development.Incidence.Sewing.Pattern.'+n for n in theorems]==names
checked = ['module\tgit_blob\tsource_sha256\tolean_sha256\tcompile_sha256\tkernel_sha256\tstrict_t0_exit\tnamed_kernel_exit\taudited_declarations']
for m in seq:
    b = (src/(m+'.lean')).read_bytes()
    for dep in re.findall(r'^import (\S+)',b.decode(),re.M):
        assert dep in prior or dep in {'Lean.Util.CollectAxioms','Mathlib.GroupTheory.Perm.Cycle.Basic'}, (m,dep)
    prior.add(m)
    c = (log/(m+'.compile')).read_bytes()
    k = (log/(m+'.kernel')).read_bytes()
    body = c.decode()
    assert body.startswith('+ lean -s131072 -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ')
    assert body.endswith('lean exit=0\n') and '\n'+sha(b)+'  '+m+'.lean\n' in body
    assert not re.search(r'error:|warning:|error\(|\bsorryAx\b|\bnative_decide\b',body)
    obj = re.findall(r'^([a-f0-9]{64})  (\S+/'+m+r'\.olean)$',body,re.M)
    assert len(obj)==1
    h,f=obj[0]
    if Path(f).exists():
        assert h==sha(Path(f).read_bytes())
    assert k.decode().splitlines()==['+ leanchecker --verbose '+m,'replaying '+m,
                                    "+ echo 'leanchecker exit=0'","leanchecker exit=0"]
    checked.append('\t'.join([m,git(b'blob',b),sha(b),h,sha(c),sha(k),'0','0',str(by_module[m])]))
compare_or_record(log/'checked.tsv',checked)
print('Strict builds and named kernels',len(seq))
print('Named axiom reports',len(names))
print('Expanded closed and axiom reports',len(ax))
