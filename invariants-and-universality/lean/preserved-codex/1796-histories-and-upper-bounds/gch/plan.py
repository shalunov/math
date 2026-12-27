from pathlib import Path as P
import csv,subprocess,hashlib,sys,collections
def tab(p):return {r['module']:r for r in csv.DictReader(open(p),delimiter='\t')}
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
p=P('gch/source-order.tsv')
assert sha(p.read_bytes())=='320afd487bfd48972cf12c2757a499ab75da0522afbaaf4b29e6bcb99e9b44e8'
allmods=tab(p);old=tab('manifest/providers.tsv');top=tab('upstream/closure.tsv')
order={}
def visit(n):
 if n in order or n not in allmods:return
 r=allmods[n]
 for i in r['imports'].split(','):
  if i:visit(i)
 if r['revision']=='this delivery':
  r['revision']='57effada280da97aa0a21df9dd96c2a331f37d3f'
  r['source']='invariants-and-universality/lean/preserved-codex/16410-constructible-gch-supplier/'+r['source']
 if n in old or n in top:
  u=old.get(n,top.get(n))
  assert r['sha256']==u['sha256'] and r['git_blob']==u.get('git_blob',u.get('git')),(r,u)
  r['role']='Positive1796' if n in old else 'upstream'
  r['object']=P('@ORIGINAL_WORKSPACE_ROOT@/Positive1796/objects' if n in old else 'upstream/objects')/(n+'.olean')
  sig=sha(r['object'].read_bytes())
  assert sig==u.get('olean_sha256',u.get('object_sha256'))
  if sig!=r['object_sha256']:print('distinct object',n)
 else:
  r['role']='dependency'
  r['object']=P('gch/objects',n+'.olean')
 order[n]=r
visit('ConstructibleGCH16410')
if __name__=='__main__':
 missing=[]
 for n,r in order.items():
  if r['role']!='dependency':continue
  f=P('gch/src',n+'.lean')
  if not f.exists():
   run=subprocess.run(['git','-C','@ORIGINAL_WORKSPACE_ROOT@/Positive1796/donor','cat-file','blob',r['git_blob']],capture_output=True)
   if run.returncode:
    missing.append(r);continue
   b=run.stdout
   assert sha(b)==r['sha256'] and git(b)==r['git_blob']
   f.write_bytes(b)
  assert sha(f.read_bytes())==r['sha256'] and git(f.read_bytes())==r['git_blob']
 print(len(order),collections.Counter(r['role'] for r in order.values()),len(missing),'missing')
 for r in missing:print(r['module'],r['revision'][:7])
