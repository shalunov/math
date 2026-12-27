"""Verify the page pieces delta from its plaintext records. Does not invoke Lean."""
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
assert len(seq) == 9 and seq[-1] == 'Audit1077Pieces' and len(set(seq)) == len(seq)
inputs = list(csv.DictReader((log/'inputs.tsv').open(),delimiter='\t'))
prior = {r['module'] for r in inputs}
assert len(inputs) == len(prior) == 190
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
rotation = next(r for r in inputs if r['module']=='IU1077RotationReadback')
assert rotation['git_blob']=='8a707b2a0f47b7cb82d0d0ab9204ba732707d70d'
assert rotation['source_sha256']=='8fa5a69bccc5da0bf72452fb8c0ad4827012d106ceddd8e8f1410a929f124e87'
assert rotation['from']=='b1402b7709f5be7f0ca97f309c46d3fd34e3c86c'
localbank = next(r for r in inputs if r['module']=='IU1077LocalBankReadback')
assert localbank['git_blob']=='435b09a892187dfc2e46d77fca99a6658ae66705'
assert localbank['source_sha256']=='cd1c75ae6d22d88cd908bbcd7cbfa65c947f172f24cf9f6d006a5e79853bd69d'
assert localbank['from']=='cab7a2a5b8a3b301067e09912b80f231099cdc31'
pins = dict(row.split('\t') for row in Path('localbank-inputs.tsv').read_text().splitlines()[1:])
assert pins['SHA256SUMS'] == 'bedb9cecc66f0e12b114342c02f180a37cc150142bb88a29d089a6efb1e6c52c'
assert pins['localbank src Git tree'] == localbank['from']
assert pins['localbank public commit'] == '95976477aa5796dc1d493b67e33e62946595535c'
assert pins['toolchain.txt'] == sha(Path('toolchain.txt').read_bytes())
assert pins['receipts/inputs.tsv'] == sha(b''.join((log/'inputs.tsv').read_bytes().splitlines(True)[:-8]))
frozen = (log/'frozen.log').read_text()
assert 'Inventory SHA256 '+sha((log/'inputs.tsv').read_bytes()) in frozen
assert frozen.endswith('All 190 frozen objects matched\nNo prior ordered outputs in cached paths\n')
for row in (tie,bank,side,raw,rotation,localbank,*(r for r in inputs if r['module'] in
        {'IU1077RawCorners','IU1077BankPositions','IU1077BankColours','IU1077SignedFaces'})):
    assert 'Nominal source '+' '.join(row[k] for k in ('module','git_blob','source_sha256','olean_sha256')) in frozen
stock = (log/'stock.sha256').read_text()
assert '884748026c0ad75ab2ea9c17b34fc8770472830258b277a20187ab739ba59edf  original-workspace/mathlib/.lake/build/lib/lean/Mathlib/GroupTheory/Perm/Cycle/Basic.olean' in stock
assert '89d67d5d700676963cf28132514991f867299a1004fa22d73ab94d16f964b5bd  original-workspace/mathlib/Mathlib/GroupTheory/Perm/Cycle/Basic.lean' in stock
assert all(line in Path('toolchain.txt').read_text() for line in stock.splitlines()[:5])
assert sha((log/'stock.sha256').read_bytes()) == '350a10a93e4c8165825d0ef1e156f29f896fd126729cc282821d7af189457012'
source_files = sorted(src.glob('*.lean'))
assert {p.stem for p in source_files} == set(seq)|{'PieceHeads'}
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
assert sha((src/'PieceHeads.lean').read_bytes()) in heads and heads.endswith('lean exit=0\n')
audit = (log/'Audit1077Pieces.compile').read_text()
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
targets = re.findall(r'^#print axioms (\S+)',(src/'Audit1077Pieces.lean').read_text(),re.M)
assert names == targets and len(names) == len(set(names)) == 70
assert set(names) <= {r[2] for r in ax}
for n in ('page_finite','raw_index','bank_index','bank_index_stem','bank_stem_index',
          'page_no_cross','arc_intervals','raw_incident','bank_avoids_site',
          'anchor_orbit','rim_coordinates','exterior_rank','exterior_ranks',
          'center_slab','slab_unique','bank_padding','bank_slab_face','bank_slab_gap',
          'pagePoint_injective','page_endpoints','spoke_injective','nested_height',
          'same_page_disjoint','bank_under_slab','opposite_baseline','spoke_intersection',
          'raw_spoke_intersection','bank_spoke_disjoint','page_vertex_iff',
          'piece_intersection','piece_disjoint_iff','fan_site_incidence','rim_serial',
          'exterior_serial','fan_empty_exterior','fan_singleton_exterior','upper_graph',
          'lower_graph','fan_graph','page_piece_readback'):
    assert 'IU1077.Cap.Development.Incidence.Sewing.Pattern.' + n in names
theorems = [n for m in seq[:-1] for n in re.findall(r'^theorem (\S+)',(src/(m+'.lean')).read_text(),re.M)]
assert ['IU1077.Cap.Development.Incidence.Sewing.Pattern.'+n for n in theorems]==names
checked = ['module\tgit_blob\tsource_sha256\tolean_sha256\tcompile_sha256\tkernel_sha256\tstrict_t0_exit\tnamed_kernel_exit\taudited_declarations']
for m in seq:
    b = (src/(m+'.lean')).read_bytes()
    for dep in re.findall(r'^import (\S+)',b.decode(),re.M):
        assert dep in prior or dep in {'Lean.Util.CollectAxioms','Mathlib.Basic.Real.Basic','Mathlib.Tactic.Linarith','Mathlib.Tactic.Ring'}, (m,dep)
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
