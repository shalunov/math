"""Check the trace checkpoint against the original build logs without running Lean."""
import collections
import csv
import hashlib
from pathlib import Path
import re

def sha(b):
    return hashlib.sha256(b).hexdigest()

def git(kind, data):
    return hashlib.sha1(kind+b' '+str(len(data)).encode()+b'\0'+data).hexdigest()

def compare_or_record(path, lines):
    data = ('\n'.join(lines)+'\n').encode()
    if path.exists():
        assert data == path.read_bytes(), path
    else:
        path.write_bytes(data)

log = Path('receipts')
seq = Path('order').read_text().split()
assert len(seq)==19 and seq[-1]=='Audit1077Trace' and len(set(seq))==len(seq)
prior = {row['module'] for row in csv.DictReader((log/'inputs.tsv').open(),delimiter='\t')}
assert 'IU1077SeedFundamental' in prior
src = Path('src')
sources = sorted(src.glob('*.lean'))
assert {p.stem for p in sources} == set(seq)|{'TraceHeads'}
tree = b''
inventory = ['path\tgit_blob\tsha256\tbytes']
for path in sources:
    b=path.read_bytes()
    blob=git(b'blob',b)
    inventory.append(f'{path}\t{blob}\t{sha(b)}\t{len(b)}')
    tree+=b'100644 '+path.name.encode()+b'\0'+bytes.fromhex(blob)
compare_or_record(Path('sources.tsv'),inventory)
print('Source tree',git(b'tree',tree))
heads=(log/'heads.log').read_text()
assert sha((src/'TraceHeads.lean').read_bytes()) in heads and heads.endswith('lean exit=0\n')
audit=(log/'Audit1077Trace.compile').read_text()
ax=[line.split(' ',3) for line in audit.splitlines() if line.startswith('AXIOMS ')]
by_module=collections.Counter(row[1] for row in ax)
assert set(by_module)==set(seq[:-1])
assert len(ax)==len({r[2] for r in ax})
assert f'Standard axiom audit passed on {len(ax)} declarations across {len(by_module)} modules.' in audit
for _,m,name,values in ax:
    assert set(re.findall(r'[A-Za-z0-9_.]+',values)) <= {'propext','Classical.choice','Quot.sound'}, (m,name,values)
named=re.findall("^'.*?' (?:depends on axioms|does not depend on any axioms)",audit,re.M)
assert len(named)==(src/'Audit1077Trace.lean').read_text().count('#print axioms ')
checked=['module\tgit_blob\tsource_sha256\tolean_sha256\tcompile_sha256\tkernel_sha256\tstrict_t0_exit\tnamed_kernel_exit\taudited_declarations']
for m in seq:
    b=(src/(m+'.lean')).read_bytes()
    for dep in re.findall(r'^import (\S+)',b.decode(),re.M):
        assert dep in prior or dep=='Lean.Util.CollectAxioms', (m,dep)
    prior.add(m)
    c=(log/(m+'.compile')).read_bytes()
    k=(log/(m+'.kernel')).read_bytes()
    body=c.decode()
    assert body.startswith('+ lean -s131072 -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ')
    assert body.endswith('lean exit=0\n') and '\n'+sha(b)+'  '+m+'.lean\n' in body
    assert not re.search(r'error:|warning:|error\(|\bsorryAx\b|\bnative_decide\b',body)
    obj=re.findall(r'^([a-f0-9]{64})  (\S+/'+m+r'\.olean)$',body,re.M)
    assert len(obj)==1
    h,f=obj[0]
    if Path(f).exists():
        assert h==sha(Path(f).read_bytes())
    assert k.decode().splitlines()==['+ leanchecker --verbose '+m,'replaying '+m,
                                    "+ echo 'leanchecker exit=0'","leanchecker exit=0"]
    checked.append('\t'.join([m,git(b'blob',b),sha(b),h,sha(c),sha(k),'0','0',str(by_module[m])]))
compare_or_record(log/'checked.tsv',checked)
print('Strict builds and named kernels',len(seq))
print('Named reports',len(named))
print('Expanded axiom reports',len(ax))
