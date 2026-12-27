"""Verify the continuous curves delta from its plaintext records. Does not invoke Lean."""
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
assert len(seq) == 9 and seq[-1] == 'Audit1077Curves' and len(set(seq)) == len(seq)
inputs = list(csv.DictReader((log/'inputs.tsv').open(),delimiter='\t'))
prior = {r['module'] for r in inputs}
assert len(inputs) == len(prior) == 209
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
pieces = next(r for r in inputs if r['module']=='IU1077PageReadback')
assert pieces['git_blob']=='fb257de04db65eafb28e8843e8ff00b757bfcc96'
assert pieces['source_sha256']=='76045a299278672efe2422725abce63cd7fe95b166d7b58df8a28eca3963e391'
assert pieces['from']=='0ee18f9d003f54d48d17bbf3050ef3d4a41fafb1'
routes = next(r for r in inputs if r['module']=='IU1077RouteReadback')
assert routes['git_blob']=='3d536aa81a6ab3ef2f403e3f2468467458851d40'
assert routes['source_sha256']=='36aabf31686b5aff0965458eb2b069ce249f7778d37cc3d9aab3d6f0e86d9000'
assert routes['olean_sha256']=='dec15f7cb09e5c08d0c99a3ac66ec6770f0dc63d130eaa9be214fb6537c7d603'
assert routes['from']=='8e1ba715d8dfd0c0ef47f562d3b888ab9082c12a'
pins = dict(row.split('\t') for row in Path('routes-inputs.tsv').read_text().splitlines()[1:])
assert pins['SHA256SUMS'] == '632673c2fd3a5236e77150371121939352e6884494f12e1664115b5bfb5951cd'
assert pins['routes src Git tree'] == routes['from']
assert pins['routes public commit'] == 'b0b20d209d894a7753cfe473ebc1e994e50b2120'
assert pins['toolchain.txt'] == sha(Path('toolchain.txt').read_bytes())
assert pins['receipts/inputs.tsv'] == sha(b''.join((log/'inputs.tsv').read_bytes().splitlines(True)[:-10]))
frozen = (log/'frozen.log').read_text()
assert 'Inventory SHA256 '+sha((log/'inputs.tsv').read_bytes()) in frozen
assert frozen.endswith('All 209 frozen objects matched\nNo prior ordered outputs in cached paths\n')
for row in (routes,pieces,*(r for r in inputs if r['module'] in
        {'IU1077PagePieces','IU1077RoutePass','IU1077RouteOrder',
         'IU1077RouteVertices','IU1077RouteIntersections'})):
    assert 'Nominal source '+' '.join(row[k] for k in ('module','git_blob','source_sha256','olean_sha256')) in frozen
topology, = csv.DictReader((log/'topology.tsv').open(),delimiter='\t')
assert topology['module']=='Mathlib.Topology.Algebra.Ring.Real'
assert topology['source_sha256']=='d132542492e51f7ffe899f4e13af6d8fc6b170958b632b763f37310707503456'
assert topology['olean_sha256']=='a3f1894f2c4c11d8bb079910931c30327286f520caa908ee0c2b18576e1bcbc3'
stock = (log/'stock.sha256').read_text()
assert '884748026c0ad75ab2ea9c17b34fc8770472830258b277a20187ab739ba59edf  original-workspace/mathlib/.lake/build/lib/lean/Mathlib/GroupTheory/Perm/Cycle/Basic.olean' in stock
assert '89d67d5d700676963cf28132514991f867299a1004fa22d73ab94d16f964b5bd  original-workspace/mathlib/Mathlib/GroupTheory/Perm/Cycle/Basic.lean' in stock
assert all(line in Path('toolchain.txt').read_text() for line in stock.splitlines()[:5])
assert sha((log/'stock.sha256').read_bytes()) == '350a10a93e4c8165825d0ef1e156f29f896fd126729cc282821d7af189457012'
source_files = sorted(src.glob('*.lean'))
assert {p.stem for p in source_files} == set(seq)|{'CurveHeads'}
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
assert sha((src/'CurveHeads.lean').read_bytes()) in heads and heads.endswith('lean exit=0\n')
audit = (log/'Audit1077Curves.compile').read_text()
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
targets = re.findall(r'^#print axioms (\S+)',(src/'Audit1077Curves.lean').read_text(),re.M)
for name in targets:
    assert '#check @'+name+'\n' in (src/'Audit1077Curves.lean').read_text()
assert names == targets and len(names) == len(set(names)) == 51
assert set(names) <= {r[2] for r in ax}
for n in ('arcCurve_image','passCurve_ends','passCurve_injective','passCurve_image',
          'passInterval_overlap','passInterval_cover','translatedPass_joint','translatedPass_agree',
          'routeCurve_restrict','routeCurve_paste','routeCurve_continuous','routeCurve_image',
          'routeCurve_ordered','routeCurve_eq_iff','routeCurve_closes','routeCurve_half_open',
          'routeCurve_intersection','routeCurve_center','routeCurve_between','empty_curves',
          'pass_parametrization','route_parametrization','surviving_curves'):
    assert 'IU1077.Cap.Development.Incidence.Sewing.Pattern.' + n in names
theorems = [n for m in seq[:-1] for n in re.findall(r'^theorem (\S+)',(src/(m+'.lean')).read_text(),re.M)]
assert ['IU1077.Cap.Development.Incidence.Sewing.Pattern.'+n for n in theorems]==names
checked = ['module\tgit_blob\tsource_sha256\tolean_sha256\tcompile_sha256\tkernel_sha256\tstrict_t0_exit\tnamed_kernel_exit\taudited_declarations']
for m in seq:
    b = (src/(m+'.lean')).read_bytes()
    for dep in re.findall(r'^import (\S+)',b.decode(),re.M):
        assert dep in prior or dep in {'Lean.Util.CollectAxioms',topology['module']}, (m,dep)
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

objects = {r['module']:(r['source_sha256'],r['olean_sha256']) for r in inputs}
objects[topology['module']] = (topology['source_sha256'],topology['olean_sha256'])
objects['Lean.Util.CollectAxioms'] = tuple(line.split()[0] for line in (log/'collect.sha256').read_text().splitlines())
imports = ['importer\timported\tsource_sha256\tolean_sha256']
new = {r['module']:r for r in csv.DictReader((log/'checked.tsv').open(),delimiter='\t')}
for m in ['CurveHeads']+seq:
    for dep in re.findall(r'^import (\S+)',(src/(m+'.lean')).read_text(),re.M):
        imports.append('\t'.join([m,dep,*objects[dep]]))
    if m in new:
        objects[m] = new[m]['source_sha256'],new[m]['olean_sha256']
compare_or_record(log/'imports.tsv',imports)
print('Explicit imports',len(imports)-1)
