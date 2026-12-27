from pathlib import Path
from subprocess import check_output
from hashlib import sha256
import re,csv,os,io
root=Path('/workspace')
E=Path(__file__).resolve().parent
T=root/'domain1794'
F=E/'manifests'
V=E/'verified'
H='36419e7542fe93458ffab3f7e265f7eda7aea655'
A='b151343cfe851b1f11638c72a4a9741644487145'
P='6fcbf322f7427c66d562949b1380a8b2cf5c36c9'
repo=root/'upstream'
prefix='invariants-and-universality/lean/preserved-codex/1794-internal-arrays/'
def git(*args):return check_output(['git','-C',repo,*args])
def sha(data):return sha256(data).hexdigest()
def blob(d):return check_output(['git','hash-object','--stdin'],input=d).decode().strip()
def doc(rev,p):return git('show',rev+':'+prefix+'manifests/'+p)
def rows(d):return list(csv.DictReader(io.StringIO(d.decode()),delimiter='\t'))
def ts(name,h,entries):
 (F/name).write_text(h.replace(' ','\t')+'\n'+''.join('\t'.join(map(str,r))+'\n' for r in entries))
for p in ['packages.tsv','print.tsv']:
 (F/p).write_bytes(doc(H,p))
pkgs={r['package']:r['git_commit'] for r in rows(doc(H,'packages.tsv'))}
print(check_output(['lean','--version']).decode().strip(),flush=True)
for n,x in pkgs.items():
 path=root/'proof/.lake/packages'/n
 if (path/'.git').exists():
  assert check_output(['git','-C',path,'rev-parse','HEAD']).decode().strip()==x,n
print('mathlib',pkgs['mathlib'],flush=True)
pr=rows(doc(H,'print.tsv'))[0]
d=git('show',P+':'+pr['path'])
assert sha(d)==pr['sha256'] and blob(d)==pr['git_blob']
print('print',P,pr['path'],sha(d),'5689-5720',flush=True)
rowsH=rows(doc(H,'closure.tsv'))
assert rowsH.pop()['module']=='AuditInternal1794'
leandir=Path(check_output(['lean','--print-prefix']).decode().strip())
roots=[Path(p) for p in os.environ['LEAN_PATH'].split(':') if p]+[leandir/'lib/lean']
def obj(m):
 name=m.replace('.','/')+'.olean'
 p=next(p/name for p in roots if (p/name).is_file())
 return sha(p.read_bytes())
pub=[];full=[]
for r in rowsH:
 m,p,s=r['module'],r['relative_path'],r['source']
 if s in ('public','delta'):
  p=(prefix if s=='delta' else '')+p
  d=git('show',H+':'+p)
  pub.append([m,H,p,blob(d),sha(d),r['olean_sha256']])
  s='shalunov/math@'+H
 else:
  d=((leandir/'src/lean' if s=='lean' else root/'proof/.lake/packages'/s)/p).read_bytes()
 assert sha(d)==r['sha256'],m
 o=obj(m)
 assert o==r['olean_sha256'],m
 full.append([len(full)+1,m,s,p,sha(d),o])
print('verified inherited',H,len(full),'public',len(pub),'closure.tsv',sha(doc(H,'closure.tsv')),flush=True)
imports=[[x['module'],x['imports']] for x in rows(doc(H,'imports.tsv')) if x['module']!='AuditInternal1794']
rowsA=rows(doc(A,'full-names-source-bindings.tsv'))
concat=b''
for r in rowsA:
 m=r['module'];p=prefix+'src/'+m+'.lean'
 d=git('show',A+':'+p)
 assert sha(d)==r['source_sha256'] and d==(T/'src'/f'{m}.lean').read_bytes() and blob(d)==r['git_blob']
 concat+=d
 if m=='AuditFaceDomain1794':continue
 o=obj(m)
 assert o==r['original_object_sha256'],m
 pub.append([m,A,p,blob(d),sha(d),o])
 full.append([len(full)+1,m,'shalunov/math@'+A,p,sha(d),o])
 imports.append([m,r['direct_imports']])
assert sha(concat)=='34b5e01b172796a8b20a8f4029bffd9f664348f73869ad2b045948944655c94a'
print('unchanged prior six',A,sha(concat),'imported five; both earlier audits excluded',flush=True)
K='8d61cdbc8a3de4867c00d51b5da6a78f52fb8141'
pre='invariants-and-universality/lean/preserved-codex/1794-ordinary-ground-valuation/'
nominal=git('show',K+':'+pre+'manifests/bindings.tsv')
project=b''
for r in rows(nominal):
 m=r['module'];p=pre+r['file']
 if m=='AuditOrdinary1794':continue
 d=git('show',K+':'+p)
 assert sha(d)==r['source_sha256'] and blob(d)==r['git_blob'] and len(d)==int(r['bytes']),m
 project+=d
 o=obj(m)
 assert o==r['olean_sha256'],m
 assert r['direct_import']==full[-1][1]
 pub.append([m,K,p,blob(d),sha(d),o])
 full.append([len(full)+1,m,'shalunov/math@'+K,p,sha(d),o])
 imports.append([m,r['direct_import']])
assert len(pub)==100 and len(full)==2695 and full[-1][1]=='IUOrdinarySets1794'
print('ordinary public',K,'17 providers verified',sha(project),'bindings.tsv',sha(nominal),flush=True)
print('public total',len(pub),'source and object checked for all',len(full),flush=True)
ts('public.tsv','module commit path git_blob sha256 warm_olean_sha256',pub)
ts('providers.tsv','order module source relative_path sha256 olean_sha256',full)
ts('provider-imports.tsv','module imports',imports)
