"""Verify the seed hyperbolicity and group obstructions checkpoint from its plaintext records. Does not invoke Lean."""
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
assert len(seq) == 30 and seq[-1] == 'Audit1077Ascent' and len(set(seq)) == len(seq)
inputs = list(csv.DictReader((log/'inputs.tsv').open(),delimiter='\t'))
stock = list(csv.DictReader((log/'stock.tsv').open(),delimiter='\t'))
prior = {r['module'] for r in inputs+stock}
assert len(inputs)==156 and len(stock)==4 and len(prior)==160
assert not prior.intersection(seq)
assert Counter(row['from'] for row in inputs)==Counter({
   'a78c92b631aa1f9c1217613cae637a3d86ab2129':79,
   '37ddd0df37676cfea7529da6c0d6d791e6c90bad':36,
   '8d61cdbc8a3de4867c00d51b5da6a78f52fb8141':41})
assert {'IU1077GradedAlternatives','IU1077Boundary','IU1077SeedTorsion','IU1077WordMetric',
        'IU1077ChamberOrders','IU1077KazhdanObstruction','IU1077Caprace'} <= prior
source_files = sorted(src.glob('*.lean'))
assert {q.stem for q in source_files} == set(seq) | {'AscentHeads'}
for q in source_files:
    if q.stem == 'Audit1077Ascent': continue
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b|set_option (debug|pp\.proofs|trace)\.',q.read_text()),q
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
assert sha((src/'AscentHeads.lean').read_bytes()) in heads and heads.endswith('lean exit=0\n')
audit = (log/'Audit1077Ascent.compile').read_text()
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
targets = re.findall(r'^#print axioms (\S+)',(src/'Audit1077Ascent.lean').read_text(),re.M)
for name in targets:
    assert '#check @'+name+'\n' in (src/'Audit1077Ascent.lean').read_text()
assert names == targets and len(names) == len(set(names)) == 171
assert set(names) <= {r[2] for r in ax}
theorems = []
for m in seq[:-1]:
    text = (src/(m+'.lean')).read_text()
    ns = re.search(r'^namespace (\S+)',text,re.M)[1]
    theorems.extend([ns+'.'+n for n in re.findall(r'^(?:@\[simp\] )?theorem (\S+)',text,re.M)])
assert theorems==names
assert {'IU1077.finite_failure','IU1077.ascent_alternative',
        'IU1077.Cap.Development.Radial.radial_four',
        'IU1077.Cap.Development.Radial.seed_hyperbolic',
        'IU1077.Cap.Development.Radial.seed_nondegenerate',
        'IU1077.Cap.Development.Radial.seed_icc',
        'IU1077.Graded.Parameters.graded_fork',
        'IU1077.Graded.Parameters.hopf_model',
        'IU1077.Graded.Parameters.prime_centralizer',
        'IU1077.Graded.Parameters.period_normalizer',
        'IU1077.Cap.Filling.elementary_cyclic',
        'IU1077.Cap.Filling.first_filling',
        'IU1077.Cap.Filling.filling_alternative'} <= set(names)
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

objects = {r['module']:(r['source_sha256'],r['olean_sha256']) for r in inputs+stock}
imports = ['importer\timported\tsource_sha256\tolean_sha256']
new = {r['module']:r for r in csv.DictReader((log/'checked.tsv').open(),delimiter='\t')}
for m in ['AscentHeads']+seq:
    for dep in re.findall(r'^import (\S+)',(src/(m+'.lean')).read_text(),re.M):
        imports.append('\t'.join([m,dep,*objects[dep]]))
    if m in new:
        objects[m] = new[m]['source_sha256'],new[m]['olean_sha256']
compare_or_record(log/'imports.tsv',imports)
print('Explicit imports',len(imports)-1)
