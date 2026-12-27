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
pin='a34145666cef5b56590ce3b9cddf1670a8c93d27'
prefix='invariants-and-universality/lean/preserved-codex/8111-zero-finite-phase-switch/'
def bind():
 assert git(read('original-workspace/iu-51f9/Source/InvariantChoice.tex'))=='2cc034353cd9a50c6549fd7924becdadce71f143'
 assert sha(read('inputs/phase-source-order.tsv'))=='5b0960c84c2bc1fd3cc477ecb84af166f949f4beeadf3fdcae51c0a44e47bb2d'
 assert read('inputs/phase-source-order.tsv')==read('../phase/source-order.tsv')
 assert sha(read('inputs/phase-receipts.tsv'))=='b202bcb8f6654ae769a8ca4971ff7c185cc175adee7ea9ec8c928442de040521'
 assert read('inputs/phase-receipts.tsv')==read('../phase/receipts.tsv')
 assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in P('inputs/lake-manifest.json').read_text()
 for tool in ['lean','leanchecker']:
  h=sha(read(shutil.which(tool)))
  assert h in P('inputs/821-toolchain.txt').read_text()
  print(tool,h)
 rows=table('inputs/phase-source-order.tsv')
 assert len(rows)==365
 out=[]
 for r in rows:
  m=r['module']
  base=P('..')
  if r['revision']=='new':
   base=P('../phase')
   r['revision']=pin
   r['path']=prefix+r['path']
  elif m.startswith('P8111'):base=P('../pos')
  elif m.startswith('N8111'):base=P('../neg')
  elif m.startswith('Z8111'):base=P('../zero')
  elif m.startswith('R8111'):base=P('../setreach')
  elif m.startswith('H8111'):base=P('../challenge')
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
  if m!='S8111Audit':out.append(r)
 assert len(out)==364
 assert out[255]['git_blob']=='97ca0037746b4e476050f795c54d162effce777e'
 assert out[265]['git_blob']=='f2994c100661c7b5450cb9811a1edfad1488877d'
 assert git(read('../pos/logs/P8111Result.kernel.log'))=='6ff9234274156a5473752a27ad3be9c10edea99b'
 assert git(read('../phase/logs/S8111Result.kernel.log'))=='8b4bbb72673d446248aba729c8725a30ea972a54'
 pins={'S8111Result':'e607d4852b35624d93f3d218c1d2ab0cb0a89cbd','P8111Result':'279e5fc4e1cff81571d9bf7b7b4de14f89c76971','P8111Region':'8ad92ce05bb5cd3db0d8de68f1165df8504a9186','N8111Result':'e368fb4c73f3ee5566cfeb76fd8e76c6d152be58','Z8111Result':'5a94395f4a107acdd1be4654b805c3688424f373','Z8111Reuse':'11b047b22b823b54377551cf8649c78cc648d159','Z8111Reply':'1ca43fc4499950d8d27f03a2578fb8e4142e38d7','H8111Rules':'7dc9ad89d2841b9c5e7db54cfb7c963d696d6416','H8111Arena':'217d04265c6f3b207b3f1a20329ec6c33832c847','R8111Result':'a0864d84fae0ba38e282c376b36548a362a8ab0d','R8111Select':'218feb201357da3eeec7153b37e9a7791861353e','H8111Shell':'4e41797d606488c2bc25a5721ddab34ca8916bce','H8111Residual':'1b37c424ab33e5a712031c7c3b2e9f17010ccbe9','H8111Quasi':'30889e7dcbc28f22cdf451881ae4b8fbb26bf21b','G8111Trees':'2780adfeecd470f0981902ac3a9c855bf2a1186c','G8111Choice':'2c9610e4638a5b1c96d742c3cde58e01672a885c','G8111Strategies':'515b523170238a48a90cbc20b66cfe8c80af1079','G8111Bridge':'b84807de4060821cfcc67de026b11d0bdd9896bb','G8111Cover':'f39b892cd2aba4f8437cb949c3e48a7262334fd1','G8111Client':'5d5156f850fb73d5a9b3b60e4450603e0603e306'}
 assert {r['module']:r['git_blob'] for r in out if r['module'] in pins}==pins
 print('Pinned game, relative, open, covering, challenge, reachability and Zero sources and objects verified:',len(out))
 for base,tab in [('../phase','receipts.tsv'),('../pos','receipts.tsv'),('../neg','receipts.tsv'),('../zero','receipts.tsv'),('../setreach','receipts.tsv'),('../challenge','receipts.tsv'),('../covering','receipts.tsv'),('../openboard','receipts.tsv'),('../relative','receipts.tsv'),('../ln','receipts.tsv'),('../dc','../relative/inputs/projection-source-order.tsv')]:
  for r in table(P(base)/tab):
   if not r['strict_log_sha256']:continue
   m=r['module']
   for key,p in [('source','src/'+m+'.lean'),('olean','build/'+m+'.olean'),('strict_log','logs/'+m+'.log'),('kernel_log','logs/'+m+'.kernel.log')]:
    assert sha(read(P(base)/p))==r[key+'_sha256'],m
 print('Unchanged provider sources, objects and original receipts. No old audit imported.')
 m='IU8111Families'
 a,=[r for r in table('../dc/inputs/pins.tsv') if r['module']==m]
 v,=[r for r in table('../dc/inputs/source-order.tsv') if r['module']==m]
 assert a['git_blob']==git(read('../src/'+m+'.lean'))=='cd22a0c0c84fe3d6dc945b6c9183144f61834e49'
 assert v['direct_imports']==','.join(srcim(read('../src/'+m+'.lean')))=='IU8111Scope'
 assert v['strict_rc']==v['named_kernel_rc']=='0'
 for key,f in [('source','src/'+m+'.lean'),('object','build/'+m+'.olean'),('strict_log','logs/'+m+'.log'),('named_kernel_log','logs/'+m+'.kernel.log')]:
  assert v[key+'_sha256']==sha(read('../'+f)),m
 tsv('inputs/family-original-row.tsv',[v])
 out.append(dict(a,revision='4a3920449e2f988044fcf66924b2bfef306c85f7',imports=v['direct_imports'],source_sha256=v['source_sha256'],olean_bytes=v['object_size'],olean_sha256=v['object_sha256']))
 print('Additional family graph source, object and originals matched.',len(out),'imports')
 tsv('inputs/imports.tsv',out)
if __name__=='__main__':bind()
