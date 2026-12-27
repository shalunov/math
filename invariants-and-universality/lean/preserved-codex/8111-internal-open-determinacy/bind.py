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
pin='6dad1659646915aae3dca99e1534b1adb71b3f67'
prefix='invariants-and-universality/lean/preserved-codex/8111-relative-board-transfer/'
kblobs={"K8111Parameter":"aea2665442c60197bb413cabbc8b2787e3f53e5a","K8111Family":"f887a1c05a95829f2987e36381552bff3a92214c","K8111Rows":"4db8dff0010f949668b8d22a4148e374eb98aea9","K8111Boards":"97ca0037746b4e476050f795c54d162effce777e"}
def bind():
 assert git(read('original-workspace/iu-51f9/Source/InvariantChoice.tex'))=='2cc034353cd9a50c6549fd7924becdadce71f143'
 assert sha(read('inputs/relative-source-order.tsv'))=='c4db2ad47ae12f3110ba42790ded4180c63b6749e862ca377fd46382b41d4672'
 assert read('inputs/relative-source-order.tsv')==read('../relative/source-order.tsv')
 assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in P('inputs/lake-manifest.json').read_text()
 for tool in ['lean','leanchecker']:
  h=sha(read(shutil.which(tool)))
  assert h in P('inputs/821-toolchain.txt').read_text()
  print(tool,h)
 rows=table('inputs/relative-source-order.tsv')
 out=[]
 for r in rows:
  m=r['module']
  base=P('..')
  if r['revision']=='new':
   base=P('../relative')
   if m!='K8111Audit':
    assert r['git_blob']==kblobs[m]
    r['revision']=pin
    r['path']=prefix+r['path']
  elif m.startswith('D8111'):base=P('../dc')
  elif r['revision'].startswith('052a8760'):base=P('../relative/provider')
  f=base/'src'/(m+'.lean')
  o=base/('obj' if base.name=='provider' else 'build')/(m+'.olean')
  b=f.read_bytes()
  assert git(b)==r['git_blob'] and sha(b)==r['source_sha256'] and sha(o.read_bytes())==r['olean_sha256'],m
  assert ','.join(srcim(b))==r['imports']
  if m!='K8111Audit':out.append(r)
 assert len(out)==256
 print('Pinned game and relative-model sources and objects verified:',len(out))
 for base,tab in [('../relative','receipts.tsv'),('../ln','receipts.tsv'),('../dc','../relative/inputs/projection-source-order.tsv')]:
  for r in table(P(base)/tab):
   if not r['strict_log_sha256']:continue
   m=r['module']
   for key,p in [('source','src/'+m+'.lean'),('olean','build/'+m+'.olean'),('strict_log','logs/'+m+'.log'),('kernel_log','logs/'+m+'.kernel.log')]:
    assert sha(read(P(base)/p))==r[key+'_sha256'],m
 print('Checked unchanged provider source, object and receipt hashes. No old audit was imported.')
 tsv('inputs/imports.tsv',out)
if __name__=='__main__':bind()
