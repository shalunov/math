from pathlib import Path as P
import hashlib,csv,re
def read(p):return P(p).read_bytes()
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def table(p):return list(csv.DictReader(P(p).open(),delimiter='\t'))
def tsv(p,rows):
 with open(p,'w') as f:
  w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n',delimiter='\t')
  w.writeheader()
  w.writerows(rows)
def srcim(b):return re.findall('^import (\\w+)',b.decode(),re.M)
import shutil
pin='5b27985e5a4cab7d640d1425518e5c5b4de2c945'
prefix='invariants-and-universality/lean/preserved-codex/8111-internal-open-determinacy/'
def bind():
 assert git(read('original-workspace/iu-51f9/Source/InvariantChoice.tex'))=='2cc034353cd9a50c6549fd7924becdadce71f143'
 assert sha(read('inputs/open-source-order.tsv'))=='0e4b3efa15a0635e012166c6e03814305b6079955493570ab79ccc5a9aadaf1d'
 assert read('inputs/open-source-order.tsv')==read('../openboard/source-order.tsv')
 assert sha(read('inputs/open-receipts.tsv'))=='0fc1e0d66e3530f93fb02d455eee8bddfbf990b71247579304e1d5c733e52956'
 assert read('inputs/open-receipts.tsv')==read('../openboard/receipts.tsv')
 assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in P('inputs/lake-manifest.json').read_text()
 for tool in ['lean','leanchecker']:
  h=sha(read(shutil.which(tool)))
  assert h in P('inputs/821-toolchain.txt').read_text()
  print(tool,h)
 rows=table('inputs/open-source-order.tsv')
 assert len(rows)==268
 out=[]
 for r in rows:
  m=r['module']
  base=P('..')
  if r['revision']=='new':
   base=P('../openboard')
   r['revision']=pin
   r['path']=prefix+r['path']
  elif m.startswith('K8111'):base=P('../relative')
  elif m.startswith('D8111'):base=P('../dc')
  elif r['revision'].startswith('052a8760'):base=P('../relative/provider')
  f=base/'src'/(m+'.lean')
  o=base/('obj' if base.name=='provider' else 'build')/(m+'.olean')
  b=f.read_bytes()
  assert git(b)==r['git_blob'] and sha(b)==r['source_sha256'] and sha(o.read_bytes())==r['olean_sha256'],m
  assert ','.join(srcim(b))==r['imports']
  if m not in {'O8111Audit','O8111Client'}:out.append(r)
 assert len(out)==266
 assert out[255]['git_blob']=='97ca0037746b4e476050f795c54d162effce777e'
 assert out[-1]['git_blob']=='f2994c100661c7b5450cb9811a1edfad1488877d'
 print('Pinned game, relative and open sources and objects verified:',len(out))
 for base,tab in [('../openboard','receipts.tsv'),('../relative','receipts.tsv'),('../ln','receipts.tsv'),('../dc','../relative/inputs/projection-source-order.tsv')]:
  for r in table(P(base)/tab):
   if not r['strict_log_sha256']:continue
   m=r['module']
   for key,p in [('source','src/'+m+'.lean'),('olean','build/'+m+'.olean'),('strict_log','logs/'+m+'.log'),('kernel_log','logs/'+m+'.kernel.log')]:
    assert sha(read(P(base)/p))==r[key+'_sha256'],m
 print('Unchanged provider sources, objects and original receipts. No old audit imported.')
 tsv('inputs/imports.tsv',out)
if __name__=='__main__':bind()
