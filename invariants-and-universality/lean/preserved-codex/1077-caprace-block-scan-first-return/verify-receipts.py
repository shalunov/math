"""Verify the block scan and wire composition from its plaintext records. Does not invoke Lean."""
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
assert len(seq) == 11 and seq[-1] == 'Audit1077Scan' and len(set(seq)) == len(seq)
inputs = list(csv.DictReader((log/'inputs.tsv').open(),delimiter='\t'))
prior = {r['module'] for r in inputs}
assert len(inputs) == len(prior) == 274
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
assert localbank['olean_sha256']=='1b320b681d2f71a6065af3ae2387491e3471521ee6c4c77ea999b82820b39b94'
assert localbank['from']=='cab7a2a5b8a3b301067e09912b80f231099cdc31'
for m,blob in [('IU1077TieQuotient','6712d186a8cfd890c1f21a2898bc68924d2c4932'),
               ('IU1077TieBlocks','ab028e3938eb32c0f3f971c3f25d52a2c3d96831'),
               ('IU1077RotationOrbit','d1fda70e466306e20bd0eca58f60385a7942bf6d')]:
    assert next(r for r in inputs if r['module']==m)['git_blob']==blob
cover = next(r for r in inputs if r['module']=='IU1077JointCoverReadback')
assert cover['git_blob']=='1054e72cb7f0bc2c26b74a383529a3b9b6333302'
assert cover['source_sha256']=='96a7f8fb478393cbe817cbb24f61931604bad7ca4a7a21527382d7765e3eb38f'
assert cover['olean_sha256']=='43bee6a9478d333fe63005453eab2e920de7a5e6d45efff64ad1b9a502a8c491'
assert cover['from']=='a5122f6d69ed170a038193ec1f3cf76eec81f725'
assert next(r for r in inputs if r['module']=='IU1077RawCorners')['git_blob']=='17d245794c7220b1e27173e54155b4aa1548cad5'
normal = next(r for r in inputs if r['module']=='IU1077NormalReadback')
assert normal['git_blob']=='f7b78b8ba0f2fb956ea08bc6962a28e4310f1377'
assert normal['source_sha256']=='b039c8786590bf2f7f881b3f025398f7848579f624f893c7da36cefb9a8f3583'
assert normal['olean_sha256']=='ef37b0577525b7b37c0587344f9c7b930a8030b0e60e618f05de915867c2d735'
assert normal['from']=='229dc5e0294d426e4d3c33eed20706300c29f627'
preweld = next(r for r in inputs if r['module']=='IU1077PreWeldReadback')
assert preweld['git_blob']=='aeda8353847ff2d64d0a4a88b23931eac600be69'
assert preweld['source_sha256']=='0b562023810b468a9dd083eb79a7950eaef5638c22484a93dbf783d48c40924d'
assert preweld['olean_sha256']=='76dace4448da31a554ad2017e993a348b4af47c26564e15a1aac27718796b720'
assert preweld['from']=='807981c42a7064bc049ad930c3cd1babc21535e8'
occ = next(r for r in inputs if r['module']=='IU1077OccurrenceReadback')
assert occ['git_blob']=='1a1d5937b15e6b25f9d9c01569a3dc9926a55d79'
assert occ['source_sha256']=='254e3fd18071fa3d2b2f95ed1fcd70d68861b22e7751aca145143bdfc4c8e492'
assert occ['olean_sha256']=='b6913d65d7ed68e2fa3e1a4266a0b3467a783b00ab1b14302d037986d4d24c89'
assert occ['from']=='fa94352dd741d593a2e1db8d3a923e46959e0555'
excursion = next(r for r in inputs if r['module']=='IU1077ExcursionReadback')
assert excursion['git_blob']=='d9173ccd9512f7332f1517736fdf460379a908bf'
assert excursion['source_sha256']=='cd032cf135aa7af853c2cfb15dce252aa42820b546d263f5ea7121fcade69d80'
assert excursion['olean_sha256']=='fd1e9196df4c6a3effea9cb0f1a3f07871b960c65168efff81c40de4a36e8f58'
assert excursion['from']=='934fdc4c63e8c2ad805b58e9afda84fe031028ad'
components = next(r for r in inputs if r['module']=='IU1077ComponentReadback')
assert components['git_blob']=='d1c51fca87668a573f3274c92c273c3ce8b8f4e3'
assert components['source_sha256']=='15f9343f4defe86e710a053dfbe3d360ffd7a2b73cb74a80f9bb326fcb2e161b'
assert components['olean_sha256']=='2d59cb0c05a77f84c81ad7c53be76a38a55f887a234aeac29d38b84a4b9a1de5'
assert components['from']=='f1fea89ba9223cf18e252a1eb84b9b6ecc186d9a'
routes = next(r for r in inputs if r['module']=='IU1077RouteReadback')
assert routes['git_blob']=='3d536aa81a6ab3ef2f403e3f2468467458851d40'
assert routes['source_sha256']=='36aabf31686b5aff0965458eb2b069ce249f7778d37cc3d9aab3d6f0e86d9000'
assert routes['olean_sha256']=='dec15f7cb09e5c08d0c99a3ac66ec6770f0dc63d130eaa9be214fb6537c7d603'
assert routes['from']=='8e1ba715d8dfd0c0ef47f562d3b888ab9082c12a'
wires = next(r for r in inputs if r['module']=='IU1077WireReadback')
assert wires['git_blob']=='7fc3630da731e757f740ca13adc6d162b829a519'
assert wires['source_sha256']=='d10685bd1144f042ebd5394f5bf3144d2806efedf694dfa7de34aee5996721b5'
assert wires['olean_sha256']=='ef965a20a852f83216a7b70a3a2f566a0b69701b88d1eed0690add6cf37e553f'
assert wires['from']=='0414272396f69a5993aa2ee4a0ca2a3e90e8dac8'
pins = dict(row.split('\t') for row in Path('wires-inputs.tsv').read_text().splitlines()[1:])
assert pins['SHA256SUMS']=='026f0fc387ef0ac6766ca1a130939ddf8942c258f43a7bd14e825950d32df1be'
assert pins['wires src Git tree']==wires['from']
assert pins['wires public commit']=='ef7d5804cd4b747b4ac8b1be34a1c6f8199d1ab0'
assert pins['toolchain.txt']==sha(Path('toolchain.txt').read_bytes())
assert pins['receipts/inputs.tsv']==sha(b''.join((log/'inputs.tsv').read_bytes().splitlines(True)[:-10]))
assert pins['receipts/checked.tsv']=='c08368a2b6cdb3f1fb4ce0a6b9ab6b90ee2148cde589548d61b712d5827dc45f'
for m,blob in [('IU1077OccurrenceBlocks','30d2a376dc22d85efa3faa2752f0f8578530cd9a'),
               ('IU1077LocalMatching','4dcb62c8582d6bf27febc7166690515a45ee3991'),
               ('IU1077LocalPositions','7cd82931bd6c60fe9a0aa2392e3af59fbee895d6'),
               ('IU1077RawOnlySigma','fa1fe2d964a33ece83c52fab021acfb7f8e7360d')]:
    assert next(r for r in inputs if r['module']==m)['git_blob']==blob
frozen = (log/'frozen.log').read_text()
assert 'Inventory SHA256 '+sha((log/'inputs.tsv').read_bytes()) in frozen
assert frozen.endswith('All 274 frozen objects matched\nNo prior ordered outputs in cached paths\n')
nominal = [l.split()[2] for l in frozen.splitlines() if l.startswith('Nominal source ')]
assert len(nominal)==len(set(nominal))==100
assert {'IU1077WireReadback','IU1077RouteReadback','IU1077ComponentReadback','IU1077WireNeighbors',
    'IU1077WireLetters','IU1077WireInvariant','IU1077WireSites','IU1077LocalPositions',
    'IU1077LocalMatching','IU1077OccurrenceBlocks','IU1077RawOnlySigma','IU1077Rotation'} <= set(nominal)
for m in nominal:
    row = next(r for r in inputs if r['module']==m)
    assert 'Nominal source '+' '.join(row[k] for k in ('module','git_blob','source_sha256','olean_sha256')) in frozen
stock = (log/'stock.sha256').read_text()
assert '884748026c0ad75ab2ea9c17b34fc8770472830258b277a20187ab739ba59edf  original-workspace/mathlib/.lake/build/lib/lean/Mathlib/GroupTheory/Perm/Cycle/Basic.olean' in stock
assert '89d67d5d700676963cf28132514991f867299a1004fa22d73ab94d16f964b5bd  original-workspace/mathlib/Mathlib/GroupTheory/Perm/Cycle/Basic.lean' in stock
assert all(line in Path('toolchain.txt').read_text() for line in stock.splitlines()[:5])
source_files = sorted(src.glob('*.lean'))
assert {p.stem for p in source_files} == set(seq)|{'ScanHeads'}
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
assert sha((src/'ScanHeads.lean').read_bytes()) in heads and heads.endswith('lean exit=0\n')
audit = (log/'Audit1077Scan.compile').read_text()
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
targets = re.findall(r'^#print axioms (\S+)',(src/'Audit1077Scan.lean').read_text(),re.M)
for name in targets:
    assert '#check @'+name+'\n' in (src/'Audit1077Scan.lean').read_text()
assert names == targets and len(names) == len(set(names)) == 72
assert set(names) <= {r[2] for r in ax}
for n in ('scan_step','scan_power','scan_in_face','scan_in_bounds','scan_local_free',
          'wrapSlot_next','wrap_scan','wrap_offset','wrap_injective','wrap_free_iff','wrap_finish',
          'wrap_rear','wrap_front','wrap_order','wrap_stem_read','wrap_interior','wrap_zero_width',
          'scan_minimal','scan_first_iff','scan_hit_iff','scan_first_unique','scan_terminal_tag',
          'scan_triangle','scan_rim_read','scan_border_read','scan_border_wrap','scan_border_singleton',
          'scan_border_empty','BlockHistory.identifies','BlockHistory.unique','scan_history_iff',
          'oriented_stroke','scan_wire_step','scan_join','boundary_wire','boundary_scan','boundary_history',
          'boundary_stems','scan_local_zero','boundary_tags','block_first_return','block_wrap_itinerary',
          'crossed_block_scan'):
    assert 'IU1077.Cap.Development.Incidence.Sewing.Pattern.' + n in names
theorems = [n for m in seq[:-1] for n in re.findall(r'^theorem (\S+)',(src/(m+'.lean')).read_text(),re.M)]
assert ['IU1077.Cap.Development.Incidence.Sewing.Pattern.'+n for n in theorems]==names
checked = ['module\tgit_blob\tsource_sha256\tolean_sha256\tcompile_sha256\tkernel_sha256\tstrict_t0_exit\tnamed_kernel_exit\taudited_declarations']
for m in seq:
    b = (src/(m+'.lean')).read_bytes()
    for dep in re.findall(r'^import (\S+)',b.decode(),re.M):
        assert dep in prior or dep == 'Lean.Util.CollectAxioms', (m,dep)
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
objects['Lean.Util.CollectAxioms'] = tuple(line.split()[0] for line in (log/'collect.sha256').read_text().splitlines())
imports = ['importer\timported\tsource_sha256\tolean_sha256']
new = {r['module']:r for r in csv.DictReader((log/'checked.tsv').open(),delimiter='\t')}
for m in ['ScanHeads']+seq:
    for dep in re.findall(r'^import (\S+)',(src/(m+'.lean')).read_text(),re.M):
        imports.append('\t'.join([m,dep,*objects[dep]]))
    if m in new:
        objects[m] = new[m]['source_sha256'],new[m]['olean_sha256']
compare_or_record(log/'imports.tsv',imports)
print('Explicit imports',len(imports)-1)
