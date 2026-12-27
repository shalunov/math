"""Independent source-only readback, without a compiler or a network checkout."""
from pathlib import Path
import hashlib,csv,re
def sha(d):return hashlib.sha256(d).hexdigest()
def rows(n):return list(csv.DictReader(Path('manifests',n+'.tsv').read_text().splitlines(),delimiter='\t'))
paths=Path('SHA256SUMS').read_text().splitlines()
for row in paths:
 h,n=row.split('  ',1)
 assert sha(Path(n).read_bytes())==h,n
order=Path('order').read_text().splitlines()
bindings=rows('bindings')
assert [r['module'] for r in bindings]==order+['AuditFull1794']
sources=[]
for r in bindings:
 d=Path(r['file']).read_bytes()
 assert len(d)==int(r['bytes']) and sha(d)==r['source_sha256']
 assert re.findall('^import (\\S+)',d.decode(),re.M)==[r['direct_import']]
 assert r['strict_status']==r['named_status']=='0'
 sources.append(d)
assert sha(b''.join(sources[:-1]))=='9954647330e75da025fbe73db98ce580ceb93ba254fd9306bf7db4e75d6b0715'
assert len(rows('public'))==100 and len(rows('closure'))==2736
assert len(rows('axioms'))==262
for r in rows('axioms'):
 assert set(r['axioms'].split(','))<={'none','propext','Classical.choice','Quot.sound'}
assert Path('verified/fresh.tsv').read_text()=='fresh\tIUFullNameProducer1794\t0\n'
print('Validated',len(paths),'files. Source and audit bytes',sum(map(len,sources)),sha(b''.join(sources)))
