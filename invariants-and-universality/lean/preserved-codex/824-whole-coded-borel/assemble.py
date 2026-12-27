"""Read-only source and object checks, then write exact §8.2.4 manifest files."""
import csv, io
from finish import *
import pins
rev='edeef4c9959f8e0c41bec79c5fe964b3edc4a2e9'
tool='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
library=P('@ORIGINAL_WORKSPACE_ROOT@/math/invariants-and-universality/lean')
meta=w/'audit'
def write(name,t):
 f=meta/name
 assert not f.exists()
 f.write_text(t)
def writej(name,x):write(name,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def gt(repo,*args):return subprocess.check_output(['git','-C',str(repo),*args])
def tree(repo,commit,sub=''):
 t=gt(repo,'ls-tree','-r',commit,'--',*([sub] if sub else [])).decode().splitlines()
 return {s.split('\t')[1]:s.split()[2] for s in t if '\t' in s}
def localpins():
 # The pinned review runs against the same frozen search roots as before.
 temp=os.environ['LEAN_PATH']
 os.environ['LEAN_PATH']=str(w/'donor/obj')+':'+str(w/'obj')+':'+old['LEAN_PATH']
 try:d=pins.verify_pins()
 finally:os.environ['LEAN_PATH']=temp
 prior={r['module']:r for r in d['modules'] if not r.get('stock')}
 assert len(prior)==480
 tree2=tree(w/'review.git',rev,pins.PUBLIC)
 byblob={v:k for k,v in tree2.items() if k.endswith('.lean')}
 for m,r in prior.items():
  if not r.get('public_path'):
   path=byblob[r['source_git_blob']]
   assert gt(w/'review.git','cat-file','blob',tree2[path])==P(r['source']).read_bytes()
   r.update(public_path=path,public_commit=rev)
 repo=w/'donor/public.git'
 T=tree(repo,pins.PIN,'invariants-and-universality/lean')
 fn='force/providers-in-order.tsv'
 rel=pins.PUBLIC+'11121-internal-product/base/receipts/providers-in-order.tsv'
 assert git(w/fn)==T[rel]=='7935225cfe29f4ef6b0ce3685169923eb202f706'
 table={r[0]:r[2:4] for r in csv.reader((w/fn).read_text().splitlines(),delimiter='\t') if r[-1]=='1'}
 x=json.loads((w/'force/ordered.json').read_bytes())
 assert len(x)==92
 for m,r in x.items():
  o=resolved(m)
  assert sha(o)==r['object_sha256']
  assert [r['source_sha256'],r['object_sha256']]==table[m]
  assert T[r['path']]==r['source_git_blob']
  if m=='CohenModel':
   assert prior[m]['object_sha256']==r['object_sha256'] and prior[m]['source_git_blob']==r['source_git_blob']
   continue
  f=w/'force/src'/(m+'.lean')
  assert gt(repo,'cat-file','blob',T[r['path']])==f.read_bytes()
  assert git(f)==r['source_git_blob'] and sha(f)==r['source_sha256']
  assert (w/'force/install'/(m+'.log')).read_text().endswith('exit 0')
  assert m not in prior
  prior[m]=dict(r,object=str(o),source=str(f),bytes=f.stat().st_size,public_path=r['path'],public_commit=pins.PIN)
 d.update(force=dict(commit=pins.PIN,path=rel,blob=T[rel],selected=len(x)))
 assert len(prior)==571
 return d,prior
def graph():
 lines=(log/'Graph.log').read_text().splitlines()
 assert lines[2]=='TRUST\t0' and lines[-1]=='exit 0' and 'COMPLETE\t10723' in lines
 g={}; proof={}
 for s in lines:
  r=s.split('\t')
  if r[0]=='MODULE':
   m=r[1]
   assert m not in g
   g[m]=list(dict.fromkeys(filter(None,r[2].split(','))))
  if r[0]=='DECL':proof[r[2]]=r[1]
 assert len(g)==5172
 for n in ['IU8111DC.TreeGame.Challenge.coded_board_determined','IU11121.Extension.presented_extension','Brief824.Game.coded_selector_transfer','Brief824.Relative.real_code_inner_model','Brief824.Degree.degree_random_transfer','Brief824.Degree.positive_counterplay','Brief824.Degree.maximum_name','Brief824.Degree.maximal_name_full','Brief824.Degree.generic_winner','IU824Pick.positive_piece',*main]:
  assert n in proof,n
 return g,proof
def packages():
 lake=library/'lake-manifest.json'
 assert sha(lake)==old['mathlib_manifest_sha256']
 pkg={r['name']:r for r in json.loads(lake.read_text())['packages']}
 roots=list(map(P,env['LEAN_PATH'].split(':')))
 versions={};trees={}
 for d in roots:
  if '/.lake/build/lib/lean' not in str(d) or d==library/'.lake/build/lib/lean':continue
  p=d.parents[3]; n=p.name
  if n in versions:continue
  rev=pkg[n]['rev']
  assert gt(p,'rev-parse','HEAD').decode().strip()==rev
  versions[n]=dict(commit=rev,repository=pkg[n]['url'])
  trees[n]=tree(p,rev)
 return roots,versions,trees
def objects():
 es=entries()
 names,defs=groups()
 uses=ax_status((log/'Axioms.log').read_text(),names+defs)
 assert uses==ax_status((log/'Endpoint.log').read_text(),main)
 for f in ['Axioms','Endpoint','Types','Graph']:
  s=(log/(f+'.log')).read_text()
  assert s.endswith('exit 0\n') and 'error:' not in s and 'warning:' not in s
 paths,versions,trees=packages()
 d,prior=localpins()
 g,proof=graph()
 fresh={r['module']:r for r in es}
 iu=set(prior)|set(fresh)
 assert not (set(fresh)&set(prior))
 assert set(fresh)<=set(g)
 rows={}; omitted=sorted(set(prior)-set(g))
 print('Frozen inputs outside this entry',omitted,flush=True)
 for m,deps in g.items():
  assert all(y in rows for y in deps), (m,deps)
  s=m.replace('.','/')
  base=next(b for b in paths if (b/(s+'.olean')).is_file())
  o=base/(s+'.olean')
  a=sha(o)
  if m in iu:
   y=(fresh if m in fresh else prior)[m]
   assert o==P(y['object']) and a==y['object_sha256'],m
   assert set(y['imports'])|{'Init'}==set(deps),m
   if isinstance(y['imports'],dict):
    assert all(rows[n]['object_sha256']==v for n,v in y['imports'].items())
   f=P(y['source'])
   if m in fresh:package,commit,rel='delta','-',str(f.relative_to(w))
   else:package,commit,rel='shalunov/math',y['public_commit'],y['public_path']
   b=git(f)
   assert b==y['source_git_blob'] and sha(f)==y['source_sha256'],m
  elif base==lib:
   p=prefix/'src/lean'
   rel='src/'+('lake/' if m.startswith('Lake.') else '')+s+'.lean'
   package,commit='leanprover/lean4',tool
   f=p/rel[4:]
   b=git(f)
  else:
   p=base.parents[3]
   package=p.name
   commit=versions[package]['commit']
   rel=s+'.lean'; f=p/rel
   b=git(f)
   assert b==trees[package][rel],(m,b,rel)
  rows[m]=dict(module=m,package=package,revision=commit,path=rel,git_blob=b,source_bytes=f.stat().st_size,source_sha256=sha(f),object_bytes=o.stat().st_size,object_sha256=a,imports=','.join(deps))
 assert list(rows)[-1]==entry
 for m,r in fresh.items():
  assert all(sha(log/k)==v for k,v in r['receipts'].items())
 assert len(names)==585 and len(defs)==184
 pub=sorted(set(r['revision'] for r in rows.values() if r['package']=='shalunov/math'))
 print('used',len(rows),'public',sum(x['package']=='shalunov/math' for x in rows.values()),'pins',pub,flush=True)
 return d,es,uses,rows,proof,versions,omitted
def assemble():
 d,es,uses,rows,proof,versions,omitted=objects()
 meta.mkdir(exist_ok=True)
 f=io.StringIO()
 tab=csv.DictWriter(f,fieldnames=list(next(iter(rows.values()))),delimiter='\t',lineterminator='\n')
 tab.writeheader();tab.writerows(rows.values())
 write('source-order.tsv',f.getvalue())
 write('new-order.txt',''.join(x['module']+'\n' for x in es))
 writej('pins.json',d)
 writej('manifest.json',dict(entry=entry,endpoints=main,lean=old['lean'],mathlib=old['mathlib'],
    manuscript=d['paper'],compiler=d['compiler'],checker=d['checker'],flags=flags,LEAN_PATH=env['LEAN_PATH'],
    packages=versions,modules=es,uses=uses,proof_traversal_nodes=10723,
    new_source_bytes=sum(e['bytes'] for e in es),new_theorems=sum(len(e['theorems']) for e in es),
    new_definitions=sum(len(e['definitions']) for e in es),closure_size=len(rows),
    additional_verified_inputs_outside_entry=omitted,
    receipts_sha256={p.name:sha(p) for p in sorted(log.iterdir())},
    tables_sha256={p.name:sha(p) for p in sorted(meta.iterdir()) if p.is_file()}))
 print('manifest',sha(meta/'manifest.json'))
if __name__=='__main__':assemble()
