"""Resolve every import from the endpoint audit environment. Read source and olean, never rerun Lean."""
from pathlib import Path as P
import re,hashlib,csv,json,os
def sha(p):
 with p.open('rb') as fh:return hashlib.file_digest(fh,'sha256').hexdigest()
def git(p):
 b=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
def table(p):return list(csv.DictReader(open(p),delimiter='\t'))
def idx(path):return {t['module']:t for t in table(path)}
def tsv(p,rows):P(p).write_text(''.join('\t'.join(map(str,row))+'\n' for row in rows))
hist=P('@ORIGINAL_WORKSPACE_ROOT@/Histories1796')
fix=P('@ORIGINAL_WORKSPACE_ROOT@/FixedCardinal')
ell=P('@ORIGINAL_WORKSPACE_ROOT@/lean-4.35.0-linux')
math=P('@ORIGINAL_WORKSPACE_ROOT@/mathlib')
wm=P('manifest')
log=P('logs/AuditWhole1796.log').read_text()
assert log.endswith('exit 0\n') and 'Axiom audit passed' in log
deps={a:list(dict.fromkeys(x for x in b.split(',') if x)) for a,b in re.findall(r'^Reachable (\S+) imports (.*)$',log,re.M)}
seen=set()
order=[]
def dfs(m):
 if m in seen:return
 seen.add(m)
 for a in deps[m]:dfs(a)
 order.append(m)
dfs('Shkarin1796')
proof=set(seen)
dfs('Lean')
assert set(deps)==seen
new={p.stem for p in P('src').glob('*.lean') if not p.stem.startswith('Audit')}
assert new<=proof,new-proof
prev=idx(hist/'manifest/import-order.tsv')
srcs={k:idx(hist/(k+'.tsv' if '/' in k else 'manifest/'+k+'.tsv')) for k in ['new-source','providers','upstream/closure','gch/closure']}
ref={P(r['path']).stem:r for r in table(hist/'manifest/references.tsv')}
roots=[P(p) for p in os.environ['LEAN_PATH'].split(':')]
pins={e['name']:e['rev'] for e in json.loads((math/'lake-manifest.json').read_text())['packages']}
pins.update({'mathlib':'56a005855ea17e0b0958f73ec801ae140b0a1679','lean-4.35.0-linux':'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'})
frozen={'Hilbert':'e1d2f092337f4622c39c374e1915275ef9df85647b1acbd3104d484ba8ef4411','ClarksonBanachHost':'a490a0dca28a8b28dd9bb06aef72b20d252ba1ceb0b7e1d1e8227b80373911bb','GroupUniversality':'2f61fb5753feb9e10b8f6e7cfbe468512e8387520f8eacde34def88a5cb9d599'}
def resolve(m):
 rel=m.replace('.','/')
 root=next(d for d in roots if (d/(rel+'.olean')).is_file())
 obj=root/(rel+'.olean')
 old=prev.get(m)
 if old and old['provider']!='standard':
  prv=old['provider']
  r=srcs[prv][m]
  pin=r.get('pin',r.get('revision','Histories1796'))
  b=r.get('git',r.get('git_blob'))
  path=r['path']
  assert old['source_sha256']==r.get('sha256',r.get('source_sha256')),m
  return ['Histories1796/'+prv,pin,path,b,old['source_sha256'],obj,sha(obj)]
 if m in new:
  p=P('src')/(m+'.lean')
  assert root==P.cwd()/'objects'
  return ['new','Lower1796',p,git(p),sha(p),obj,sha(obj)]
 if m in frozen:
  r=ref[m]
  p=root/(rel+'.lean')
  assert sha(p)==r['sha256'] and git(p)==r['git_blob'] and sha(obj)==frozen[m]
  return ['public','shalunov/math@'+r['pin'],r['path'],git(p),sha(p),obj,sha(obj)]
 if root==hist/'gch/library':
  assert m=='Mathlib.Tactic.DeriveCountable' or obj.resolve().is_relative_to(math)
  root=math/'.lake/build/lib/lean'
 if root==ell/'lib/lean':
  repo=ell
  src=ell/'src/lean'
  if rel.split('/')[0]=='Lake':src=src/'lake'
 else:
  repo=root.parents[3]
  src=repo
 p=src/(rel+'.lean')
 assert p.is_file(),p
 return ['standard',repo.name+'@'+pins[repo.name],p.relative_to(repo),'-',sha(p),obj,sha(obj)]
data=[['module','role','origin','pin','source','git_blob','source_sha256','local_object','object_sha256','imports']]
for m in order:
 row=resolve(m)
 if m in prev:
  prevrow=prev[m]
  assert prevrow['source_sha256']==row[4] and prevrow['object_sha256']==row[6],(m,prevrow,row)
  assert prevrow['imports']==','.join(deps[m]),m
 data.append([m,'proof' if m in proof else 'audit',*row,','.join(deps[m])])
tsv(wm/'whole-order.tsv',data)
tsv(wm/'analytic.tsv',[data[0]]+[r for r in data[1:] if r[0] in frozen])
print(len(order),len(proof),len(new),len(seen&prev.keys()),len(frozen),len(seen-prev.keys()-new-frozen.keys()))
