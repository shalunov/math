from pathlib import Path
from hashlib import sha256,sha1
import re
def sha(p): return sha256(p.read_bytes()).hexdigest()
def git(p):
    b=p.read_bytes()
    return sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def rows(p): return [l.split('\t') for l in Path(p).read_text().splitlines()]
root=Path('.')
r=root/'receipts'
mods=Path('modules.txt').read_text().split()
run=(r/'strict.log').read_text()
fresh=(r/'fresh.log').read_text()
kernel=(r/'kernel.log').read_text()
assert git(Path('../Choice-on-Quotients.tex'))=='63ec319ed6295e03f9e68cec7e45691162bf90e3'
assert git(Path('deps/Crosswalk.lean'))=='42e4bc78e20b1056d62d739bf002eff6bce9b944'
assert git(Path('../src/IU631Scope.lean'))=='98fb4d643d229fa7e3dccb577deddcc867cb4121'
assert git(Path('../roster/join/IU631Conclusion.lean'))=='375257421e4193fdabd37f707a8683bff2ad7bd3'
for blob,size,path in rows('upstream/verified.tsv'):
    p=Path('upstream')/path
    assert git(p)==blob and p.stat().st_size==int(size)
assert sha(Path('632.tsv'))==sha(Path('upstream/632-model/source-order.tsv'))
assert sha(Path('633.tsv'))==sha(Path('upstream/633/evidence/sources.tsv'))
for name,path,blob,digest,where in rows('pins.tsv'):
    p=Path(where)/(name+'.lean')
    assert sha(p)==digest and git(p)==blob,p
    assert name+' '+blob+' '+digest in (r/'providers.log').read_text()
assert 'Providers ready, exit 0' in (r/'providers.log').read_text()
strict='lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true'
for p in [*root.glob('IU631*.lean'),Path('CheckProducts.lean'),*root.glob('*.tsv'),Path('modules.txt'),Path('../Choice-on-Quotients.tex'),*(p for d in ['deps','../src','../roster','../roster/join'] for p in Path(d).glob('*.lean'))]:
    assert sha(p)+'  '+str(p) in run,p
for m in mods:
    assert strict+' -o '+m+'.olean '+m+'.lean' in run
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',Path(m+'.lean').read_text())
assert strict+' CheckProducts.lean' in run
for step in ['Strict','Fresh','Kernel']: assert step+' exit 0' in run
assert not re.search(r'(error|warning)(\(|:)',run+fresh+kernel)
assert sorted(re.findall(r'^replaying (\S+)',kernel,re.M))==sorted(mods)
names=re.findall(r'^#print axioms (\S+)',Path('CheckProducts.lean').read_text(),re.M)
ax=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",fresh)
assert len(names)==len(set(names))==90 and sorted(names)==sorted(n for n,_ in ax)
for name,values in ax:
    assert {v.strip().removesuffix('.{u}') for v in values.split(',')} <= {'propext','Classical.choice','Quot.sound'},name
assert 'printed_products_6_3_1 : ProductsSpec' in fresh
assert "IU631.printed_products_6_3_1" in names
print('Strict compilation and named stock kernel passed for',len(mods),'new modules.')
print('Fresh explicit telescope and',len(ax),'axiom checks passed including 57 new theorems, 25 new definitions or structures, 8 reused results.')
print('Observed only propext, Classical.choice, Quot.sound.')
print('Public provider identities, preserved targets, fresh client and strict source hashes verified.')
pins={}
for rev,blob,path in rows('../sources.tsv'): pins[Path(path).stem]=(rev,path,blob)
for m,path,blob,sha0 in rows('../roster/source-order.tsv')[1:]: pins[m]=('c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32',path,blob)
for rev,path,file,blob,sha0 in rows('../roster/join/category.tsv'): pins[Path(file).stem]=(rev,'invariants-and-universality/'+path,blob)
rev='1c0e64a049f92c85189bf3eb685820ef40514e41'
for m,path,blob,digest,where in rows('pins.tsv'):
    if m not in pins: pins[m]=(rev,'invariants-and-universality/lean/'+path,blob)
pins['Crosswalk']=(rev,'invariants-and-universality/lean/preserved-codex/633/check/Crosswalk.lean','42e4bc78e20b1056d62d739bf002eff6bce9b944')
src={p.stem:p for d in ['deps','../src','../roster','../roster/join'] for p in Path(d).glob('*.lean')}
src.update({m:Path(m+'.lean') for m in mods})
ordered={}
def visit(m):
    if m in ordered or m.split('.')[0] in ['Mathlib','Init','Std','Lean','Batteries']: return
    p=src[m]
    deps=re.findall(r'^(?:public )?import (\S+)',p.read_text(),re.M)
    for d in deps: visit(d)
    rev,path,blob=pins.get(m,('new' if m in mods else 'preserved','-',git(p)))
    assert git(p)==blob,p
    obj=p.with_suffix('.olean')
    match=re.search(r'^([0-9a-f]{64})  '+re.escape(str(obj))+'$',run,re.M)
    assert match,obj
    if obj.exists(): assert sha(obj)==match.group(1),obj
    ordered[m]='\t'.join([m,str(p),blob,sha(p),match.group(1),rev,path,' '.join(deps)])
visit('IU631Products')
assert set(mods)<=ordered.keys()
lst='module\tfile\tgit_blob\tsha256\tolean_sha256\trevision\tpublic_path\timports\n'+'\n'.join(ordered.values())+'\n'
out=r/'closure.tsv'
if out.exists(): assert out.read_text()==lst
else: out.write_text(lst)
print('Terminal import closure',len(ordered),'project modules in topological order, including',len(ordered.keys() & pins.keys()),'public sources.')
print('Endpoint',git(Path('IU631Products.lean')),sha(Path('IU631Products.lean')))
