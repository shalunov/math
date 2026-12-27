"""Read-only consistency audit of the archived sources, source order and recorded checks."""
from pathlib import Path
from hashlib import sha256,sha1
import csv,re,os
os.chdir(Path(__file__).resolve().parent)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def git(p):
 s=p.read_bytes()
 return sha1(b'blob %d\0'%len(s)+s).hexdigest()
def rows(p):return list(csv.DictReader(Path(p).read_text().splitlines(),delimiter='\t'))
if Path('SHA256SUMS').exists():
 for rec in Path('SHA256SUMS').read_text().splitlines():
  h,f=rec.split('  ',1)
  assert digest(Path(f))==h,f
donors=rows('providers.tsv')
old=Path('upstream/222-internal-support')
assert len(donors)==51 and rows('PUBLIC-ORDER.tsv')==donors[:50]
assert git(Path('PUBLIC-ORDER.tsv'))=='0f36131a1b09ca16d1648893252e7c7e65f86818'
for d in rows('upstream/records.tsv'):
 p=Path('upstream')/d['repo_path'].split('preserved-codex/')[1]
 assert d['git_blob']==git(p) and d['sha256']==digest(p)
assert len(rows(old/'order.tsv'))==28
for d,e in zip(rows(old/'order.tsv'),donors):
 assert list(d.values())==list(e.values()),d['module']
assert (old/'new-order.txt').read_text().split()==[d['module'] for d in donors[28:50]]
assert len((old/'sources.sha256').read_text().splitlines())==22
for rec in (old/'sources.sha256').read_text().splitlines():
 h,f=rec.split()
 assert digest(Path('lib')/f)==h
for d in donors:
 p=Path('lib')/(d['module']+'.lean')
 assert d['git_blob']==git(p) and d['source_sha256']==digest(p),p
order=Path('order.txt').read_text().split()+['RN223Audit']
mods=[d['module'] for d in donors]+order
assert len(mods)==len(set(mods))==67
records=rows('manifest.tsv')
assert [d['module'] for d in records]==mods
reach={}
names=[]
for j,d in enumerate(records):
 m=d['module'];p=Path(d['file']);o=d['olean_sha256'];s=p.read_text()
 assert p.stem==m and git(p)==d['git_blob'] and digest(p)==d['sha256'] and p.stat().st_size==int(d['bytes'])
 imports=re.findall(r'^import (\w+)',s,re.M)
 assert d['direct_imports']==','.join(imports)
 assert set(imports)<=set(mods[:j])|{'Lean'}
 reach[m]=set(imports)
 comp=Path(d['compiler_record']).read_text()
 source=d['sha256']+'  '+m+'.lean'
 obj=o+'  '+m+'.olean'
 assert source in comp and obj in comp and ': error:' not in comp
 if d['role']=='provider':
  if m=='IU222InternalLaw':
   r=Path('upstream/222-native-internal-law/receipts/proof.log').read_text()
   assert source in r and o in r and 'kernel exit 0' in r
  continue
 assert comp.count(source)==2 and d['git_blob'] in comp
 assert 'lean -j3 -t0 -DwarningAsError=true -DautoImplicit=false -o '+m+'.olean '+m+'.lean' in comp
 assert 'strict compiler exit 0' in comp and ': warning:' not in comp
 assert 'Lean (version 4.35.0' in comp and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in comp
 ker=Path(d['kernel_record']).read_text()
 assert source in ker and obj in ker and '+ leanchecker -v '+m+'\nreplaying '+m+'\n' in ker
 assert 'named kernel exit 0' in ker
 assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',s)
 names.extend('IU223FO.'+n for n in re.findall(r'^(?:def|theorem) (\S+)',s,re.M))
todo=['RN223Audit'];seen=set()
while todo:
 m=todo.pop()
 if m not in seen:
  seen.add(m);todo.extend(reach.get(m,set()))
assert seen==set(mods)|{'Lean'}
assert len(names)==len(set(names))==158
names.extend('IU222FO.'+n for n in ['singleton_reader','essential_of_inputs','simultaneous_of_ad','full_product'])
proofs=Path('receipts/RN223Audit.strict').read_text()
idx=Path('receipts/named-axioms.txt').read_text().splitlines()
assert idx==[x for x in proofs.splitlines() if x.startswith("'IU") and 'axioms' in x]
assert [line.split("'")[1] for line in idx]==names
for n,line in zip(names,idx):
 assert re.search(r'^@?'+re.escape(n)+r'\.\{',proofs,re.M),n
 assert line.split("'")[2] in [' does not depend on any axioms',' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]'],line
print('Verified all 51 pinned providers, 15 proof modules, 1 audit, direct imports and reachable closure.')
print('Matched 16 pairs of strict and kernel receipts to source and object hashes.')
print('Matched 158 new declarations and 4 upstream terms to original axiom output. No additional axioms.')
