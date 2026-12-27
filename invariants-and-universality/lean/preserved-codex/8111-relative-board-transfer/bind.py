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
dp='14df7202249092ac1866834a1d6db70b979784b3'
rp='052a8760a2de3c14d9523ef2d5706efcf780f786'
db='invariants-and-universality/lean/preserved-codex/8111-dc-projection/'
rb='invariants-and-universality/lean/preserved-codex/824-relative-inner-model/'
def srcim(b):return re.findall('^import (\\w+)',b.decode(),re.M)
def bind():
 assert git(read('original-workspace/iu-51f9/Source/InvariantChoice.tex'))=='2cc034353cd9a50c6549fd7924becdadce71f143'
 assert git(read('inputs/projection-source-order.tsv'))=='956b36c6b2895c07a43b0b7596a28c9f4d289f2c'
 assert git(read('inputs/SOURCE-DELIVERY.tsv'))=='fd2d820465a52df089b8339607659a6d8177c690'
 assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in P('inputs/lake-manifest.json').read_text()
 stock=table('inputs/projection-source-order.tsv')
 rel={r['module']:r for r in table('inputs/SOURCE-DELIVERY.tsv')}
 pinned={}
 def check(m,pin,path,f,b,g,s,o):
  src=read(f)
  obj=read(b)
  assert sha(src)==s and git(src)==g and sha(obj)==o,m
  row=dict(module=m,revision=pin,path=path,git_blob=g,imports=','.join(srcim(src)),source_sha256=s,olean_bytes=len(obj),olean_sha256=o)
  if m in pinned:
   assert m=='CohenModel'
   assert all(row[k]==pinned[m][k] for k in row if k!='revision')
  else:pinned[m]=row
 for r in stock:
  m=r['module']
  d=r['origin']=='new'
  root=P('../dc' if d else '..')
  check(m,dp if d else r['origin'],(db if d else '')+r['path'],root/'src'/(m+'.lean'),root/'build'/(m+'.olean'),r['git_blob'],r['source_sha256'],r['olean_sha256'])
  if d:
   for kind,ext in [('strict','.log'),('kernel','.kernel.log')]:
    assert sha(read(root/'logs'/(m+ext)))==r[kind+'_log_sha256']
 print('Frozen game chain verified, including the audit:',len(stock))
 for r in table('../ln/receipts.tsv'):
  m=r['module']
  for key,p in [('source','src/'+m+'.lean'),('olean','build/'+m+'.olean'),('strict_log','logs/'+m+'.log'),('kernel_log','logs/'+m+'.kernel.log')]:
   assert sha(read('../ln/'+p))==r[key+'_sha256']
 print('Separate LN sources, objects and logs verified, excluded from the import graph.')
 required=P('inputs/824-order.txt').read_text().split()
 for m in required:
  r=rel[m]
  f,b=('../src','../build') if m=='CohenModel' else ('provider/src','provider/obj')
  check(m,rp,r['published_source'],f+'/'+m+'.lean',b+'/'+m+'.olean',r['git_blob'],r['source_sha256'],r['original_olean_sha256'])
 print('Relative source and original olean matches including shared CohenModel:',len(required))
 assert len(pinned)==253
 out={}
 def visit(m):
  if m in {'Lean','Init',''} or m in out:return
  r=pinned[m]
  for i in r['imports'].split(','):visit(i)
  out[m]=r
 visit('D8111Boards')
 visit('RelativeZFC824')
 assert set(pinned)-set(out)=={'D8111Audit'}
 print('Joint pinned prerequisite count:',len(out))
 tsv('inputs/imports.tsv',list(out.values()))
if __name__=='__main__':bind()
