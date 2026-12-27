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
pin='544d14c6a82150b206be185db783e27610920b81'
prefix='invariants-and-universality/lean/preserved-codex/8111-closed-challenge-arena/'
def bind():
 assert git(read('original-workspace/iu-51f9/Source/InvariantChoice.tex'))=='2cc034353cd9a50c6549fd7924becdadce71f143'
 assert sha(read('inputs/challenge-source-order.tsv'))=='b6c10cecbca029086fe95ee2786243154b65876c95bbd25d4ed163a8c8085459'
 assert read('inputs/challenge-source-order.tsv')==read('../challenge/source-order.tsv')
 assert sha(read('inputs/challenge-receipts.tsv'))=='0c61f6a13a5a2ead5931e304a5790ba88e339c65839011e673aa921059050292'
 assert read('inputs/challenge-receipts.tsv')==read('../challenge/receipts.tsv')
 assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in P('inputs/lake-manifest.json').read_text()
 for tool in ['lean','leanchecker']:
  h=sha(read(shutil.which(tool)))
  assert h in P('inputs/821-toolchain.txt').read_text()
  print(tool,h)
 rows=table('inputs/challenge-source-order.tsv')
 assert len(rows)==299
 out=[]
 for r in rows:
  m=r['module']
  base=P('..')
  if r['revision']=='new':
   base=P('../challenge')
   r['revision']=pin
   r['path']=prefix+r['path']
  elif m.startswith('G8111'):base=P('../covering')
  elif m.startswith('O8111'):base=P('../openboard')
  elif m.startswith('K8111'):base=P('../relative')
  elif m.startswith('D8111'):base=P('../dc')
  elif r['revision'].startswith('052a8760'):base=P('../relative/provider')
  f=base/'src'/(m+'.lean')
  o=base/('obj' if base.name=='provider' else 'build')/(m+'.olean')
  b=f.read_bytes()
  assert git(b)==r['git_blob'] and sha(b)==r['source_sha256'] and sha(o.read_bytes())==r['olean_sha256'],m
  assert ','.join(srcim(b))==r['imports']
  if m!='H8111Audit':out.append(r)
 assert len(out)==298
 assert out[255]['git_blob']=='97ca0037746b4e476050f795c54d162effce777e'
 assert out[265]['git_blob']=='f2994c100661c7b5450cb9811a1edfad1488877d'
 pins={'H8111Shell':'4e41797d606488c2bc25a5721ddab34ca8916bce','H8111Residual':'1b37c424ab33e5a712031c7c3b2e9f17010ccbe9','H8111Quasi':'30889e7dcbc28f22cdf451881ae4b8fbb26bf21b','G8111Trees':'2780adfeecd470f0981902ac3a9c855bf2a1186c','G8111Choice':'2c9610e4638a5b1c96d742c3cde58e01672a885c','G8111Strategies':'515b523170238a48a90cbc20b66cfe8c80af1079','G8111Bridge':'b84807de4060821cfcc67de026b11d0bdd9896bb','G8111Cover':'f39b892cd2aba4f8437cb949c3e48a7262334fd1','G8111Client':'5d5156f850fb73d5a9b3b60e4450603e0603e306'}
 assert {r['module']:r['git_blob'] for r in out if r['module'] in pins}==pins
 print('Pinned game, relative, open, covering and challenge sources and objects verified:',len(out))
 for base,tab in [('../challenge','receipts.tsv'),('../covering','receipts.tsv'),('../openboard','receipts.tsv'),('../relative','receipts.tsv'),('../ln','receipts.tsv'),('../dc','../relative/inputs/projection-source-order.tsv')]:
  for r in table(P(base)/tab):
   if not r['strict_log_sha256']:continue
   m=r['module']
   for key,p in [('source','src/'+m+'.lean'),('olean','build/'+m+'.olean'),('strict_log','logs/'+m+'.log'),('kernel_log','logs/'+m+'.kernel.log')]:
    assert sha(read(P(base)/p))==r[key+'_sha256'],m
 print('Unchanged provider sources, objects and original receipts. No old audit imported.')
 tsv('inputs/imports.tsv',out)
if __name__=='__main__':bind()
