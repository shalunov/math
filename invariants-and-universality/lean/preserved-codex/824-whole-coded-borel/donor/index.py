import pathlib, json, os, hashlib, subprocess, csv, sys
from pathlib import Path
base=Path(__file__).resolve().parent
rows={r['module']:r for r in csv.DictReader(open(base/'order.tsv'),delimiter='\t')}
order={}
def visit(m):
 if m in order:return
 r=rows[m]
 for n in r['imports'].split(','):
  if n and n!='Lean':visit(n)
 order[m]=r
visit("I8111Read")
assert len(order)==419
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
blob=lambda f:hashlib.sha1(b'blob '+str(f.stat().st_size).encode()+b'\0'+f.read_bytes()).hexdigest()
pin='bb216c1b4a63260d65a8b60a0973bf8cefb3ffa4'
missing={}
old={}
for m,row in order.items():
 f=next((Path(p)/(m+'.olean') for p in os.environ['LEAN_PATH'].split(':') if (Path(p)/(m+'.olean')).is_file() and Path(p)!=base/'obj'),None)
 if f:
  assert sha(f)==row['olean_sha256'],m
  old[m]=str(f)
 else:
  missing[m]=row['path'] if row['revision']!='new' else 'invariants-and-universality/lean/preserved-codex/8111-whole-cone-content/'+row['path']
assert len(old)==152
if __name__=='__main__': print(json.dumps(missing))
