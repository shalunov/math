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
pin='3bbc10d46846f9fd5b632dd3dac03e15ec355723'
prefix='invariants-and-universality/lean/preserved-codex/8111-internal-game-coverings/'
def bind():
 assert git(read('original-workspace/iu-51f9/Source/InvariantChoice.tex'))=='2cc034353cd9a50c6549fd7924becdadce71f143'
 assert sha(read('inputs/covering-source-order.tsv'))=='84f3fbbc7f9a015beeacf22db8622649cffd68f1d67197e0ea7fd0d3c5aba686'
 assert read('inputs/covering-source-order.tsv')==read('../covering/source-order.tsv')
 assert sha(read('inputs/covering-receipts.tsv'))=='907faed7808c67b3eb658616f3797fb85fbd81f9818e93f4b0b81e3e35083770'
 assert read('inputs/covering-receipts.tsv')==read('../covering/receipts.tsv')
 assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in P('inputs/lake-manifest.json').read_text()
 for tool in ['lean','leanchecker']:
  h=sha(read(shutil.which(tool)))
  assert h in P('inputs/821-toolchain.txt').read_text()
  print(tool,h)
 rows=table('inputs/covering-source-order.tsv')
 assert len(rows)==285
 out=[]
 for r in rows:
  m=r['module']
  base=P('..')
  if r['revision']=='new':
   base=P('../covering')
   r['revision']=pin
   r['path']=prefix+r['path']
  elif m.startswith('O8111'):base=P('../openboard')
  elif m.startswith('K8111'):base=P('../relative')
  elif m.startswith('D8111'):base=P('../dc')
  elif r['revision'].startswith('052a8760'):base=P('../relative/provider')
  f=base/'src'/(m+'.lean')
  o=base/('obj' if base.name=='provider' else 'build')/(m+'.olean')
  b=f.read_bytes()
  assert git(b)==r['git_blob'] and sha(b)==r['source_sha256'] and sha(o.read_bytes())==r['olean_sha256'],m
  assert ','.join(srcim(b))==r['imports']
  if m!='G8111Audit':out.append(r)
 assert len(out)==284
 assert out[255]['git_blob']=='97ca0037746b4e476050f795c54d162effce777e'
 assert out[265]['git_blob']=='f2994c100661c7b5450cb9811a1edfad1488877d'
 pins={'G8111Bridge':'b84807de4060821cfcc67de026b11d0bdd9896bb','G8111Cover':'f39b892cd2aba4f8437cb949c3e48a7262334fd1','G8111Client':'5d5156f850fb73d5a9b3b60e4450603e0603e306'}
 assert {r['module']:r['git_blob'] for r in out if r['module'] in pins}==pins
 print('Pinned game, relative, open and covering sources and objects verified:',len(out))
 for base,tab in [('../covering','receipts.tsv'),('../openboard','receipts.tsv'),('../relative','receipts.tsv'),('../ln','receipts.tsv'),('../dc','../relative/inputs/projection-source-order.tsv')]:
  for r in table(P(base)/tab):
   if not r['strict_log_sha256']:continue
   m=r['module']
   for key,p in [('source','src/'+m+'.lean'),('olean','build/'+m+'.olean'),('strict_log','logs/'+m+'.log'),('kernel_log','logs/'+m+'.kernel.log')]:
    assert sha(read(P(base)/p))==r[key+'_sha256'],m
 print('Unchanged provider sources, objects and original receipts. No old audit imported.')
 tsv('inputs/imports.tsv',out)
if __name__=='__main__':bind()
