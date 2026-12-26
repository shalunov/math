"""Bind recorded evidence to the delivered sources. Run from the archive root."""
from pathlib import Path
from hashlib import sha256
import re
import csv
import sys

root = Path(__file__).resolve().parent
receipts=Path(sys.argv[1]) if len(sys.argv)>1 else root/'receipts'
def log(name):return (receipts/(name+'.log')).read_text()
def digest(path):return sha256((root/path).read_bytes()).hexdigest()
mods=(root/'modules.txt').read_text().splitlines()
names=(root/'theorems.txt').read_text().splitlines()
assert len(set(mods))==len(mods)==16 and len(set(names))==len(names)==82
strict,custom,stock,exp,ax=map(log,['strict','named-kernel','replay','exports','axioms'])
for m in mods:
    f=m+'.lean'
    assert digest(f)+'  '+f in strict
    assert 'PASS strict '+m+'\n' in strict
    ident=re.search(r'^([0-9a-f]{64})  obj/'+m+r'\.olean$',strict,re.M).group(0)
    assert all(ident in s for s in [custom,stock,exp])
for f in ['Kernel.lean','modules.txt','theorems.txt','Inspect.lean']:
    assert digest(f)+'  '+f in strict
assert sha256((receipts/'axioms.log').read_bytes()).hexdigest()+'  receipts/axioms.log' in strict
for name in names:
    assert 'PASS Lean.Kernel.Environment.replay '+name+' with unchanged type and proof' in custom
    if "'"+name+"' does not depend on any axioms" in ax:continue
    match=re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",ax)
    assert match and {s.strip() for s in match[1].split(',')} <= {'propext','Quot.sound','Classical.choice'},name
for k in ['leanchecker','leanchecker-paranoid']:
    assert 'PASS '+k+' '+' '.join(mods) in stock
    for target in ['IU16411.internal_topology IU16411.Top.pseudometric_refinement','IU16411.model_transfer']:
        assert 'PASS '+k+' '+target in exp
        assert 'PASS nanoda_bin '+target in exp
assert 'Proof present IU16411.beyond_metrizable_hosts_16411' in exp
assert exp.count("Exported axioms ['Classical.choice', 'Quot.sound', 'propext']")==3
assert log('closure').endswith('PASS 169 modules in the local transitive closure, plus two audit drivers\n')
for row in csv.DictReader((root/'closure.tsv').open(),delimiter='\t'):
    if row['stage']!='public':assert digest(row['path'])==row['sha256']
    assert 'PASS '+row['stage']+' '+row['module']+' '+row['git_blob'] in log('closure')
print('PASS 16 source/object bindings, 82 named replay and axiom reports, module and independent export checks, 171 manifest entries')
