from pathlib import Path
from hashlib import sha256,sha1
import csv,re
def sha(p): return sha256(p.read_bytes()).hexdigest()
def git(p):
    b=p.read_bytes()
    return sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def rows(p): return list(csv.DictReader(open(p),delimiter='\t'))
r=Path('receipts')
mods=Path('modules.txt').read_text().splitlines()
raw=rows('sources.tsv')
old=rows(r/'imports.tsv')
complete=rows(r/'closure.tsv')
assert old==[x for x in complete if x['revision']!='new']
assert [{k:v for k,v in x.items() if k!='olean_sha256'} for x in complete]==raw
assert [x['module'] for x in complete if x['revision']=='new']==mods
assert len(complete)==181 and len(old)==167
assert len(set(x['module'] for x in complete))==len(complete)
seen=set()
for x in complete:
    for imp in x['imports'].split():
        assert imp in seen or imp in ['Lean','Init','Mathlib.Basic.ExistsUnique'],imp
    seen.add(x['module'])
    assert re.fullmatch('[0-9a-f]{64}',x['olean_sha256'])
    assert x['revision'] in ('preserved','new') or re.fullmatch('[0-9a-f]{40}',x['revision'])
    if x['revision']=='new':
        assert git(Path(x['file']))==x['git_blob'] and sha(Path(x['file']))==x['sha256']
assert 'IU631Products' not in seen and 'IU631Conclusion' not in seen
strict=(r/'strict.log').read_text()
fresh=(r/'fresh.log').read_text()
kernel=(r/'kernel.log').read_text()
cmd='lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true'
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in strict
assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in strict
assert '63ec319ed6295e03f9e68cec7e45691162bf90e3' in strict
for path in ['env','verify.sh','bind.py','modules.txt','sources.tsv','CheckArbitrary.lean',
             'receipts/imports.tsv','receipts/closure.tsv','receipts/fresh.log','receipts/kernel.log']:
    assert sha(Path(path))+'  '+path in strict,path
decl=[]
for m in mods:
    assert cmd+' -o '+m+'.olean '+m+'.lean' in strict
    row=next(x for x in complete if x['module']==m)
    assert row['sha256']+'  '+m+'.lean' in strict
    assert row['olean_sha256']+'  '+m+'.olean' in strict
    text=Path(m+'.lean').read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',text)
    decl.extend(('IU631Arbitrary.'+n,k) for k,n in re.findall(r'^(theorem|def|abbrev) (\S+)',text,re.M))
assert cmd+' CheckArbitrary.lean' in strict
assert 'leanchecker --verbose '+' '.join(mods) in strict
assert all(s+' exit 0' in strict for s in ('Strict','Fresh','Kernel'))
assert strict.rstrip().endswith('Bound sources and objects unchanged')
assert not re.search(r'(?:error|warning)(?:\(|:)',kernel+fresh+strict,re.I)
assert sorted(re.findall(r'^replaying (\S+)',kernel,re.M))==sorted(mods)
names=re.findall(r'^#print axioms (\S+)',Path('CheckArbitrary.lean').read_text(),re.M)
assert len(decl)==121 and len(names)==len(set(names))==135
assert {n for n,k in decl}=={n for n in names if n.startswith('IU631Arbitrary.')}
ax=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",fresh,re.M)
no=re.findall(r"^'([^']+)' does not depend on any axioms",fresh,re.M)
assert sorted(names)==sorted([n for n,_ in ax]+no)
for n,values in ax:
    assert {v.strip().removesuffix('.{u}') for v in values.split(',')} <= {'propext','Classical.choice','Quot.sound'},n
terminal='IU631Arbitrary.printed_products_6_3_1'
assert terminal in names and 'theorem '+terminal+'.{u} : ∀ (M : Model.{u})' in fresh
assert 'IU631Arbitrary.products_omega' in names
print('Checked',terminal)
print(len(mods),'new modules passed strict compilation, fresh import and named stock leanchecker replay.')
print('The fresh client checks the explicit telescope and prints the theorem and underlying definitions.')
print(len(names),'axiom reports including',sum(k=='theorem' for n,k in decl),'new theorems,',sum(k!='theorem' for n,k in decl),'new definitions or abbreviations and',len(names)-len(decl),'reused theorems.')
print('Axiom union restricted to propext, Classical.choice and Quot.sound.')
print('Ordered closure:',len(complete),'modules including',sum(x['revision']=='preserved' for x in old),'unchanged prior roster modules and',sum(x['revision']!='preserved' for x in old),'public inputs.')
print('Direct package imports beyond this list are Init, Lean and Mathlib.Basic.ExistsUnique.')
print('Receipt, module and source identity checks passed.')
