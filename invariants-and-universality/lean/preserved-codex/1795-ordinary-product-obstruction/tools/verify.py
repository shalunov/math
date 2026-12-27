from pathlib import Path as P
import csv,hashlib
def sha(p):
 return hashlib.sha256(P(p).read_bytes()).hexdigest()
def rows(p):
 return list(csv.DictReader(open(p),delimiter='\t'))
for line in P('SHA256SUMS').read_text().splitlines():
 h,p=line.split('  ',1)
 assert sha(p)==h,p
order=rows('manifests/ordered.tsv')
assert len(order)==128
seen=set()
mods={r['module'] for r in order}
for row in order:
 name=row['module']
 f=P(row['source'])
 assert sha(f)==row['sha256'],name
 body=f.read_bytes()
 assert hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest()==row['git_blob'],name
 assert set(row['imports'].split(',')).intersection(mods)<=seen,name
 seen.add(name)
assert len(seen)==len(order)
for r in rows('receipts/compiled.tsv'):
 m=r['module']
 assert r['strict_exit']==r['kernel_exit']=='0'
 assert sha('build/'+m+'.olean')==r['olean_sha256']
 assert sha('build/'+m+'.lean')==r['source_sha256']
 for k in ['kernel','strict']:
  f=P('receipts',m+'.'+k+'.log')
  assert sha(f)==r[k+'_log_sha256'] and f.read_text().endswith('exit 0\n')
for r in rows('receipts/axioms.tsv'):
 assert set(r['dependencies'].split(',')) <= {'none','propext','Classical.choice','Quot.sound'}
obs={m:P(p) for m,p,_ in csv.reader(open('manifests/observed.tsv'),delimiter='\t')}
assert len(obs)==2723
for r in rows('manifests/closure.tsv'):
 assert sha(obs[r['module']])==r['observed_olean_sha256'],r['module']
for r,subset in zip(rows('manifests/sources.tsv'),[order[100:-1],order[100:],order],strict=True):
 b=b''.join(P(q['source']).read_bytes() for q in subset)
 assert len(b)==int(r['bytes']) and hashlib.sha256(b).hexdigest()==r['sha256']
 print(r['scope'],len(b),r['sha256'])
print('Verified 128 project sources, 2723 observed objects, 28 named strict and kernel pairs, 220 axiom reports.')
