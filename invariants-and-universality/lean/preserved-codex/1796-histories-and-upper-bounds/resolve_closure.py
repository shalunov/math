from pathlib import Path as P
import json,re,os,hashlib,csv
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(p):
 b=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
def table(path):return list(csv.DictReader(open(path),delimiter='\t'))
def tsv(path,rows):P(path).write_text(''.join('\t'.join(map(str,row))+'\n' for row in rows))
def lines(p):return P(p).read_text().splitlines()
project={r['module'] for f in ['manifest/new-source.tsv','manifest/providers.tsv','upstream/closure.tsv','gch/closure.tsv'] for r in table(f)}
deps={a:list(dict.fromkeys(x for x in b.split(',') if x)) for a,b in re.findall(r'^Reachable (\S+) imports (.*)$',P('logs/AuditJointBounds1796.log').read_text(),re.M)}
def dfs(m):
 if m in seen:return
 seen.add(m)
 for n in deps[m]:dfs(n)
 order.append(m)
seen=set()
order=[]
dfs('JointBounds1796')
proof=set(seen)
dfs('Lean')
assert set(deps)==seen
paths=list(map(P,os.environ['LEAN_PATH'].split(':')))
math=P('@ORIGINAL_WORKSPACE_ROOT@/mathlib')
ell=P('@ORIGINAL_WORKSPACE_ROOT@/lean-4.35.0-linux')
pins={e['name']:e['rev'] for e in json.loads((math/'lake-manifest.json').read_text())['packages']}
pins.update({'mathlib':'56a005855ea17e0b0958f73ec801ae140b0a1679','lean-4.35.0-linux':'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'})
def find(m):
 rel=m.replace('.','/')
 root=next(d for d in paths if (d/(rel+'.olean')).is_file())
 if root==P('@ORIGINAL_WORKSPACE_ROOT@/Histories1796/gch/library'):
  if (root/(rel+'.olean')).is_symlink() or (root/(rel+'.olean')).resolve().is_relative_to(math):
   root=math/'.lake/build/lib/lean'
  else:
   assert m=='Mathlib.Tactic.DeriveCountable'
   return [m,math.name,pins[math.name],rel+'.lean',sha(math/(rel+'.lean')),'gch/library/'+rel+'.olean',sha(root/(rel+'.olean'))]
 if root==ell/'lib/lean':
  repo=ell
  src=ell/'src/lean'
  if rel.split('/')[0]=='Lake':src=src/'lake'
 else:
  repo=root.parents[3]
  src=repo
 p=src/(rel+'.lean')
 obj=root/(rel+'.olean')
 assert p.is_file(),p
 return [m,repo.name,pins[repo.name],p.relative_to(repo),sha(p),obj.relative_to(repo),sha(obj)]
rows=[['module','package','pin','source','source_sha256','object','object_sha256']]
reach=[['module','reason','provider','imports']]
for m in order:
 if m not in project:rows.append(find(m))
 reach.append([m,'proof' if m in proof else 'audit','project' if m in project else 'standard.tsv',','.join(deps[m])])
tsv('manifest/standard.tsv',rows)
tsv('manifest/combined-order.tsv',reach)
print(len(order),len(proof),len(project&proof),len(rows)-1)
rev='cfacdbc92e354d4e8bb69b31e30f2c812b5ec7af'
f=P('@ORIGINAL_WORKSPACE_ROOT@/Embedding1796/Shkarin1796-Embedding/src')
base='invariants-and-universality/'
refs=[['pin','path','git_blob','sha256','role']]
for c,path,local,role,h in [
 ('6fcbf322f7427c66d562949b1380a8b2cf5c36c9','Source/Boundary-of-Universality.tex',P('@ORIGINAL_WORKSPACE_ROOT@/FixedCardinal/provenance/Boundary-of-Universality.tex'),'5803-5845','3405598aa5649ec089a6998847d2ebdaf4b58f4c'),
 (rev,'lean/group/GroupUniversality.lean',f/'GroupUniversality.lean','ordinary model-theoretic template','2402651dc82f7d8382116a0eb678da28140d0612'),
 (rev,'lean/preserved-codex/1796-banach/ClarksonBanachHost.lean',f/'ClarksonBanachHost.lean','ordinary Banach template','1aa45ee78f89e96321075e2f6d5a09980fd0c9ca'),
 (rev,'lean/preserved-codex/1796-represented-embeddings/src/Hilbert.lean',f/'Hilbert.lean','ordinary p=2 endpoint','77cd26f99b020d05a50e1c5e63aa34a85b14876e')]:
 assert git(local)==h
 refs.append([c,base+path,h,sha(local),role])
tsv('manifest/references.tsv',refs)
