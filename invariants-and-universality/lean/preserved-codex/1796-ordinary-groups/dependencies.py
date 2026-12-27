from warm import *
from collections import Counter
import io
def write(p,names,rows):
 with open(p,'w') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(names.split());w.writerows(rows)
pin='fd8721389c0108b1013e503a506e76d0ca408ef9'
root=P('donor')
d=root/'invariants-and-universality/lean/preserved-codex'
o=d/'1794-ordinary-sets'; i=d/'1794-internal-arrays'
proofs=tab(o/'SOURCE-DELIVERY.tsv')
delta=tab(i/'manifests/delta.tsv')
delta.update(tab(i/'manifests/full-names-source-bindings.tsv'))
binding=tab(o/'manifests/bindings.tsv')
used=[v.split()[0] for v in P('imports.list').read_text().splitlines()]
def combined(x):
 return {r['module']:r for r in csv.DictReader(io.StringIO(''.join(p.read_text() for p in sorted((o/'manifests').glob(x+'.tsv.part-*')))),delimiter='\t')}
don=combined('closure')
assert len(don)==2696 and not (set(don)-set(ext)-set(proofs))
if __name__=='__main__':
 libs={'lean':P('../lean-4.35.0-linux/src/lean'),'mathlib':P('../mathlib')}
 rows=[]
 for m,r in ext.items():
  f=libs.get(r['package'],P('../mathlib/.lake/packages')/r['package'])/r['source_path']
  assert sh(f)==r['source_sha256'],(m,f)
  x=obj(m)
  assert sh(x)==r['object_sha256'],(m,x)
  if m in don:assert don[m]['sha256']==r['source_sha256'],m
  rows.append([*r.values(),str(f),str(x),don[m]['olean_sha256'] if m in don else ''])
 write('manifest/external.tsv','module package commit source_path source_sha256 object_sha256 source_file object_file public1794_object_sha256',rows)
 print('verified',len(rows),'external providers',sum(m in don for m in ext),'shared')
 diff=[m for m in ext if m in don and don[m]['olean_sha256']!=ext[m]['object_sha256']]
 print('public donor different external oleans',len(diff),diff)
 common=proofs.keys()&warm.keys()
 assert len(common)==57 and len(used)==len(set(used))==41
 print('shared project olean differences',len([m for m in common if warm[m]['object_sha256']!=proofs[m]['original_object_sha256']]))
 print('public missing object differences',len([m for m in used if sh(obj(m))!=proofs[m]['original_object_sha256']]))
