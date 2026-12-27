"""Verify each file in the warm dependency closure in manifest order."""
import hashlib,pathlib,sys,csv
P=pathlib.Path
dirs=dict(zip(['823','881','shift','821'],zip(sys.argv[1::2],sys.argv[2::2]),strict=True))
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
seen=set()
with open('Dependencies.tsv') as f:
 rows=csv.DictReader(f,delimiter='\t')
 print(*rows.fieldnames,sep='\t')
 for r in rows:
  m=r['module']
  d,o=dirs[r['set']]
  b=(P(d)/(m+'.lean')).read_bytes()
  assert P(r['source']).name==m+'.lean'
  assert sha(b)==r['source_sha256'] and blob(b)==r['git_blob'],m
  assert sha((P(o)/(m+'.olean')).read_bytes())==r['olean_sha256'],m
  edges=[s.split()[1] for s in b.decode().splitlines() if s.startswith('import ')]
  assert ','.join(edges)==r['imports'],m
  assert m not in seen and set(edges)<=seen|{'Lean'},m
  seen.add(m)
  print(*r.values(),sep='\t')
assert len(seen)==90
