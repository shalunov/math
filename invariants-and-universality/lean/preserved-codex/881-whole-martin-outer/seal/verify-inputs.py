"""Verify all source and object pins in the search path before and after the new checks."""
from pathlib import Path as P
import os,csv,json,hashlib,sys
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def rows(f):return csv.DictReader(open(f),delimiter='\t')
dirs=json.loads(os.environ['IU881_SOURCES'])
math=P(os.environ['IU881_MATH'])
assert blob((math/'lake-manifest.json').read_bytes())=='2ab1e1ec496feeb59ff237306fd57620d6d971c0'
search=[P(p) for p in os.environ['LEAN_PATH'].split(':')]
assert search[0].resolve()==P('run/objects').resolve()
def verify(r,path):
 b=path.read_bytes()
 m=r['module']
 assert sha(b)==r['source_sha256'] and blob(b)==r['git_blob'],m
 ps=[p/(m.replace('.','/')+'.olean') for p in search if (p/(m.replace('.','/')+'.olean')).exists()]
 assert len(ps)==1,(m,ps)
 assert sha(ps[0].read_bytes())==r['olean_sha256'],m
 return b
stock=set()
for r in rows('../Platform.tsv'):
 g=r['group']
 p=math if g=='mathlib' else math/'.lake/packages'/g
 verify(r,p/r['path'])
 stock.add(r['module'])
assert len(stock)==925 and 'Mathlib.ModelTheory.Definability' in stock
seen={'Lean','Mathlib.ModelTheory.Definability'}
for r in rows('Providers.tsv'):
 m=r['module']
 assert m not in seen
 b=verify(r,P(dirs[r['group']])/(m+'.lean'))
 im=[line.split()[1] for line in b.decode().splitlines() if line.startswith('import ')]
 assert ','.join(im)==r['imports'] and set(im)<=seen,m
 seen.add(m)
assert len(seen)==940
for n in ['../Platform.tsv','Providers.tsv','../run/source-order.tsv','Modules.txt','Heads.txt','../decoder/extra.tsv','check.sh','verify-inputs.py','verify-receipts.py','verify-chain.py']:
 print(sha(P(n).read_bytes()),n,sep='  ')
