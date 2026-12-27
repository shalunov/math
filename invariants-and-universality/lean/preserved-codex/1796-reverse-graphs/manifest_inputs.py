import csv,hashlib,subprocess,os,re
from pathlib import Path as P
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def gitblob(p):return subprocess.check_output(['git','hash-object',p],text=True).strip()
def tab(p):return {r['module']:r for r in csv.DictReader(p.open(),delimiter='\t')}
def write(p,cols,rows):
 with open(p,'w',newline='') as stream:
  w=csv.writer(stream,delimiter='\t',lineterminator='\n')
  w.writerow(cols.split())
  w.writerows(rows)
o=P('original-workspace/OrdinaryGroups1796')
meta=o/'manifest'
assert sha(o/'SHA256SUMS')=='943daea5869a2ab1ec3a71912cfb8c194e0206d264cfa061c2961df922bfcd42'
assert sha(meta/'replay-order.tsv')=='4992e012688d6885d5da808b9f614eeb279f3855fc9931acd2633a9185e2cfb9'
assert sha(o/'src/OrdinaryReadout1796.lean')=='8577f9e2a179aa3bce169e94333c8d37adbe5eb80c0de6363e95493048c51a49'
old=tab(meta/'replay-order.tsv')
external=tab(meta/'external.tsv')
def obj(m):
 suf=m.replace('.','/')+'.olean'
 paths=[P(d)/suf for d in os.environ['LEAN_PATH'].split(':') if (P(d)/suf).is_file()]
 assert len(paths)==1,(m,paths)
 return paths[0]
if __name__=='__main__':
 inputs=[o/'SHA256SUMS',o/'src/OrdinaryReadout1796.lean',meta/'replay-order.tsv',meta/'new-source.tsv',meta/'provider-comparison.tsv',meta/'external.tsv',meta/'pins.tsv',meta/'print.tsv',meta/'input-manifests.tsv']
 write('manifest/input-references.tsv','path bytes sha256 git_blob',[(str(f),f.stat().st_size,sha(f),gitblob(f)) for f in inputs])
 rows=[]
 for m,t in external.items():
  f=(o/t['source_file']).resolve()
  x=obj(m)
  assert x==P(t['object_file']),m
  assert sha(f)==t['source_sha256'] and sha(x)==t['object_sha256'],m
  rows.append([m,t['package'],t['commit'],t['source_path'],t['source_sha256'],t['object_sha256'],str(f),str(x)])
 write('manifest/external.tsv','module package commit source_path source_sha256 object_sha256 source_file object_file',rows)
 print('External source and object identities',len(rows))
