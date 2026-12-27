"""Verify the corner quotient delta from its plaintext records. Does not invoke Lean."""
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
assert len(seq) == 8 and seq[-1] == 'Audit1077Tie' and len(set(seq)) == len(seq)
inputs = list(csv.DictReader((log/'inputs.tsv').open(),delimiter='\t'))
prior = {r['module'] for r in inputs}
assert len(inputs) == len(prior) == 167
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
source_files = sorted(src.glob('*.lean'))
assert {p.stem for p in source_files} == set(seq)|{'TieHeads'}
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
assert sha((src/'TieHeads.lean').read_bytes()) in heads and heads.endswith('lean exit=0\n')
audit = (log/'Audit1077Tie.compile').read_text()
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
targets = re.findall(r'^#print axioms (\S+)',(src/'Audit1077Tie.lean').read_text(),re.M)
assert names == targets and len(names) == len(set(names)) == 73
assert set(names) <= {r[2] for r in ax}
for n in ('suffix_walk','cut_compatible','joint_stem','splice_sound','Tie.used',
          'point_mem_iff','encode_turned','Bank.encoded','Weld.encoded','face_sequence',
          'exterior_sequence','Block.first_encoded','Block.next_encoded','Tie.encoded',
          'joint_left','joint_right','splice_iff','tie_iff','exact_support','equiv_root',
          'equiv_offset','equiv_exterior','empty_vertices','equiv_occ','equiv_address',
          'joint_pair','corner_equality','corner_crosswalk'):
    assert 'IU1077.Cap.Development.Incidence.Sewing.Pattern.' + n in names
checked = ['module\tgit_blob\tsource_sha256\tolean_sha256\tcompile_sha256\tkernel_sha256\tstrict_t0_exit\tnamed_kernel_exit\taudited_declarations']
for m in seq:
    b = (src/(m+'.lean')).read_bytes()
    for dep in re.findall(r'^import (\S+)',b.decode(),re.M):
        assert dep in prior or dep=='Lean.Util.CollectAxioms', (m,dep)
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
