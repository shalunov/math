"""Offline source and receipt verification. This check does not invoke Lean."""
from pathlib import Path
import csv,json,hashlib
if not __debug__: raise ValueError('enable assertions')
def lines(path):return Path(path).read_text().splitlines()
def sha(d):return hashlib.sha256(d).hexdigest()
def blob(d):return hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()
def table(f):return list(csv.DictReader(open(f),delimiter='\t'))
for line in lines('SHA256SUMS'):
    h,p=line.split('  ',1)
    assert sha(Path(p).read_bytes())==h,p
order=lines('order')
sel=lines('selected')
stock=set(lines('logs/stock.txt'))
inh=table('inherited.tsv')
mods={x['module'] for x in inh}
assert len(mods)==len(inh)==312 and mods.issubset(stock)
assert set(x.split('.')[0] for x in stock-mods)<={'Mathlib','Lean','Init','Std','Aesop','Batteries','ImportGraph','Qq','Plausible','ProofWidgets','Lake','LeanSearchClient'}
assert not set(order).intersection(stock)
assert lines('base')==['IU1772Genuine']
assert len(sel)==len(set(sel))==112
assert len(order)==len(set(order))==22
assert [x['module'] for x in table('sources.tsv')]==order
known=mods.copy()
for x in table('sources.tsv'):
    m=x['module']
    data=Path(x['file']).read_bytes()
    assert sha(data)==x['sha256'] and blob(data)==x['git_blob']
    deps=[s.split()[1] for s in data.decode().splitlines() if s.startswith('import ')]
    assert deps==x['imports'].split() and set(deps)<=known
    known.add(m)
    log=lines('logs/'+m+'.log')
    assert log==[x['sha256']+'  '+m+'.lean', 'lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o '+m+'.olean '+m+'.lean','exit 0'],m
assert sha(Path('statement.tex').read_bytes())=='48eaccf4d017a97f3f713c394680ec71c0a6c3b5f98063af7cbfe5cacf2b4029'
assert lines('logs/status.txt')==[s+' PASS exit 0' for s in ['entrypoint','named-replay','axiom-audit','leanchecker']]
assert lines('logs/leanchecker.txt')==['replaying IU1772Relative']
assert lines('logs/endpoint.txt')[-1]=="'MixedBV.Ground.Relative.uni_val_mixed_interpretation' depends on axioms: [propext, Classical.choice, Quot.sound]"
r=lines('logs/replay.txt')
assert [s[10:] for s in r if s.startswith('KERNEL OK ')]==sel
assert r[-1]=='OK 22 project modules, 640 declarations, 253 theorems. No project axioms. Generated recursion helpers excluded 3.'
a=lines('logs/axioms.txt')
assert a[-1]=='audit\t22\t640\t253\tPASS'
assert set(sel)<={s.split('\t')[2] for s in a if s.startswith('theorem\t')}
assert '4.35.0' in lines('logs/lean-version.txt')[0]
print('PASS 312 inherited modules, 22 new source hashes and strict logs, 112 named kernel checks, 640 declarations, 253 theorem axiom audits, entrypoint and leanchecker')
