"""Read-only verification of previously run Lean and kernel processes.
Keep the endpoint-only checkpoint intact and include the two downstream results.
"""
import runpy,sys,csv,json
from pathlib import Path
sys.argv=['validate.py','checked']
r=runpy.run_path('validate.py')
rows,receipts,decls,sha=[r[k] for k in ('rows','receipts','decls','sha')]
def put(n,s):
 p=Path('evidence')/n
 if p.exists():
  assert p.read_bytes()==s.encode()
 else:
  p.write_bytes(s.encode())
 print(n,sha(p))
def tsv(n,rows):
 put(n,''.join('\t'.join(map(str,row))+'\n' for row in rows))
for name,data,digest in [
 ('ordered',rows,'4bb1d37c8f834cc12e0825bc53e493132497b8000fe00505e5d093ee1232762c'),
 ('receipts',receipts,'42abeb6fc86b950779ae04d6e15f8261aa7dc74c68a2b68b1bf09f6284bf1cdf'),
 ('axioms',decls,'4c34826444f0e35f5060747405b782f1e37ca4f0557d3aab7d934725f1e95558')]:
 p='evidence/'+name+'.tsv'
 assert sha(p)==digest
 old=list(csv.reader(open(p),delimiter='\t'))
 assert old==[list(map(str,item)) for item in data[:len(old)]]
 tsv('all-'+name+'.tsv',data)
assert len(rows)==95 and len(receipts)==56 and len(decls)==1032
mods={a[0]:a for a in rows[1:]}
seen=set()
def visit(n):
 if n in seen:return
 seen.add(n)
 for i in mods[n][-1].split(','):
  if i:visit(i)
for n in ['Endpoint','OriginalBlocks','Marked']:
 visit('IUActualSurvival'+n)
 print('reachable',n,len(seen))
assert seen==set(mods)
pin=r['pin']
idx=json.load(open('tree.json'))
assert pin==idx['sha']
gh={e['path']:e for e in idx['tree']}
src='invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex'
assert gh[src]['sha']=='da972ca469bce352e9ab5ee6363e88fdb1e833f6'
assert gh[src]['size']==273874
# Additional blob identities read via github.fetch_file at the same pin,
# because this recursive tree listing truncates before verified/components.
extra=dict([["invariants-and-universality/lean/verified/components/actual-ground-forcing/IUActualGroundForcing.lean","5b13f7236a8d7f588a83e88923c4911070dcad10"],["invariants-and-universality/lean/verified/components/actual-ground-forcing/IUValuation.lean","a2b97b9a68e57ec938407f813546eeee777e4e1a"],["invariants-and-universality/lean/verified/components/actual-ground-forcing/IUCheckGround.lean","4ec427b82301795443ee016b1f1ae07a12cb98a3"],["invariants-and-universality/lean/verified/components/actual-ground-forcing/IUInternalEq.lean","c06a64f93c8d0638801a10965424fa1ddd8ea902"],["invariants-and-universality/lean/verified/components/actual-ground-forcing/IUAtomicTruth.lean","835e0d7408393a7bf629e8541ab3092708a36a16"],["invariants-and-universality/lean/verified/components/actual-ground-forcing/IUDecisions.lean","badc8f3e83e35d623bad9449bc68fd46a05f9696"]])
cross=[['commit','path','blob','bytes','verification'],[pin,src,gh[src]['sha'],gh[src]['size'],'tree+github.fetch_file']]
new=[]
for mod,length,h,git,obj,s,o,origin,imp in rows[1:]:
 if origin=='new-local':
  new.append((s,h));continue
 path=origin.split(':',1)[1]
 if path in extra:
  assert git==extra[path]
  how='github.fetch_file'
 else:
  assert git==gh[path]['sha'] and int(length)==gh[path]['size']
  how='tree'
 cross.append([pin,path,git,length,how])
assert len(new)==55 and len(cross)==41
tsv('public.tsv',cross)
put('sources.sha256',''.join(h+'  '+s+'\n' for s,h in sorted(new)))
print('lines',sum(v[1] for v in receipts[1:]))
print('verified all 39 public provider blobs at',pin)
