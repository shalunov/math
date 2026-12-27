"""Populate missing compiler imports from immutable public Lean libraries only."""
import csv,os,hashlib,subprocess
from pathlib import Path as P
def sha(d):return hashlib.sha256(d).hexdigest()
dirs=[P(d) for d in os.environ['IU881_IMPORTS'].split(':')]
assert not P('objects/IU863Programs.olean').exists()
env={**os.environ,'LEAN_PATH':str(P('objects').resolve())+':'+os.environ['IU881_IMPORTS']}
seen={r['module'] for r in csv.DictReader(open('../Providers.tsv'),delimiter='\t')}
for r in csv.DictReader(open('extra.tsv'),delimiter='\t'):
 m=r['module']
 assert not any((d/(m+'.olean')).exists() for d in dirs) and m not in seen,m
 f=P('in/'+m+'.lean')
 b=f.read_bytes()
 assert sha(b)==r['source_sha256'] and hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==r['git_blob'],m
 im=[l.split()[1] for l in b.decode().splitlines() if l.startswith('import ')]
 assert set(im)<=seen and ','.join(im)==r['imports'],m
 o=P('objects/'+m+'.olean')
 if not o.exists():
  subprocess.run(['lean','-t0','-j2','-DautoImplicit=false','-DwarningAsError=true','-R','in','-o',o,f],env=env,check=True)
 assert sha(o.read_bytes())==r['olean_sha256'],(m,sha(o.read_bytes()),r['olean_sha256'])
 seen.add(m)
 print(m,flush=True)
