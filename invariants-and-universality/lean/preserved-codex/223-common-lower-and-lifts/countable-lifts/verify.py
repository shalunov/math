"""Check the delivered delta offline without running Lean or altering source files."""
from pathlib import Path as P
import csv,hashlib,re,os
os.chdir(P(__file__).resolve().parent)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(p):
 b=p.read_bytes()
 return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
def rows(p):return list(csv.DictReader(P(p).read_text().splitlines(),delimiter='\t'))
if P('SHA256SUMS').exists():
 for line in P('SHA256SUMS').read_text().splitlines():
  sha,f=line.split('  ',1)
  assert digest(P(f))==sha,f
r=rows('SOURCE-ORDER.tsv')
refs=rows('donor/PORTABLE-SOURCE-ORDER.tsv')
assert git(P('donor/PORTABLE-SOURCE-ORDER.tsv'))=='e8d136295f3656747733dd9c547d9f6a48ed3bd3'
seen=set()
for d in r:
 assert d['module'] not in seen and set(filter(None,d['imports'].split(',')))<=seen|{'Lean'}
 seen.add(d['module'])
assert len(r)==144
for x,y in zip(r[:104]+r[-9:-1],refs[:112]):
 assert x['path']==y['canonical_source']
 assert all(x[k]==y[k] for k in ['module','sha256','object_sha256','git_blob','imports'])
for x in r[-9:-1]:
 m=x['module']
 for ext in ['kernel','strict']:
  s=P('donor/logs/'+m+'.'+ext).read_text()
  assert x['sha256'] in s and x['object_sha256'] in s and 'exit 0' in s
assert 'STANDARD ONLY 73' in P('donor/logs/Audit.txt').read_text()
assert all(x['revision_or_archive_sha256']=='7ff72697aff0e2998699fa9f189f2d646bd342c44072149c15cfcb1625110a0e' for x in r[104:119])
assert [x['module'] for x in r[119:135]]==P('order.txt').read_text().split()+['J223Audit']
for x in r[119:135]+r[-1:]:
 p=P(x['path'])
 assert git(p)==x['git_blob'] and digest(p)==x['sha256']
 assert ','.join(re.findall(r'^import (\w+)$',p.read_text(),re.M))==x['imports']
 assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b',p.read_text())
 if x['role']=='unchecked client':
  assert p.name=='J223Internal.lean' and x['object_sha256']=='-'
  continue
 m=x['module']
 c=P('receipts/'+m+'.strict').read_text()
 k=P('receipts/'+m+'.kernel').read_text()
 src=x['sha256']+'  '+m+'.lean'
 obj=x['object_sha256']+'  '+m+'.olean'
 assert c.count(src)==2 and x['git_blob'] in c and obj in c
 assert src in k and obj in k
 assert 'lean -j3 -t0 -DwarningAsError=true -DautoImplicit=false -o '+m+'.olean '+m+'.lean' in c
 assert 'strict compiler exit 0' in c and ': warning:' not in c and ': error:' not in c
 assert 'Lean (version 4.35.0' in c and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in c
 assert '+ leanchecker -v '+m+'\nreplaying '+m+'\n' in k and 'named kernel exit 0' in k
a=P('receipts/J223Audit.strict').read_text()
decl=rows('declarations.tsv')
names=[d['declaration']for d in decl]
ax=P('receipts/named-axioms.txt').read_text().splitlines()
assert len(ax)==151 and len(names)==len(set(names))==140
assert [l.split("'")[1] for l in ax[:140]]==names
assert all(l.endswith(' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]') and l in a for l in ax)
print('Checked delta hashes and receipt bindings for 15 proof modules and one audit.')
print('140 explicit new declarations, 11 imported checks, standard axioms only.')
print('Old V0 and public sources are referenced by immutable digests. J223Internal is a separate uncompiled client.')
