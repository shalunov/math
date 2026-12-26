from pathlib import Path
import subprocess,csv,re,os,hashlib,shutil
q=Path('receipts')
def sha(p):
 with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(s):return {r['module']:r for r in csv.DictReader((q/(s+'.tsv')).open(),delimiter='\t')}
def cmd(*c):return subprocess.check_output(c,text=True).strip()
def git(repo,*c):return cmd('git','-C',repo,*c)
def do_tsv(name,head,rows):
 with (q/(name+'.tsv')).open('w') as out:
  t=csv.writer(out,delimiter='\t',lineterminator='\n')
  t.writerow(head.split());t.writerows(rows)
book='6fcbf322f7427c66d562949b1380a8b2cf5c36c9'
tex='invariants-and-universality/Source/InvariantChoice.tex'
prefix='invariants-and-universality/lean/preserved-codex/'
assert git('base','rev-parse','HEAD')=='6942d50582e4eff0cf241a90741c523e02d4bcdc'
assert git('mathlib','rev-parse','HEAD')=='56a005855ea17e0b0958f73ec801ae140b0a1679'
assert not git('base','status','--porcelain') and not git('mathlib','status','--porcelain')
print('book',book,tex,git('base','rev-parse',book+':'+tex))
print('public',git('base','rev-parse','HEAD'))
print('mathlib',git('mathlib','rev-parse','HEAD'))
print(cmd('lean','--version'))
assert cmd('lean','--githash')=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
for n in ['lean','leanchecker']:
 p=shutil.which(n)
 print(p,sha(p))
for f in ['911/source-order.tsv','921-scoped/README.md','921-scoped/receipts/closure.tsv','921-scoped/receipts/sources.tsv','921-scoped/receipts/modules.tsv','211/source-order.tsv']:
 p=prefix+f
 print(p,git('base','rev-parse','HEAD:'+p),sha(Path('base',p)))
a=read('original911');b=read('original921');joint=read('joint');cone=read('receiver');resolved=read('resolution')
assert (len(a),len(b),len(joint),len(cone))==(140,43,182,180)
cat='IUBorelCategoryStock'
assert a.keys()&b.keys()=={cat,'TauKU'}
assert a['TauKU']==b['TauKU']
assert a[cat]['git_blob']=='ddf93ec69dbd363f84a9abdc1215a5d30d4bf25a'
assert b[cat]['git_blob']==joint[cat]['git_blob']=='5b90705e730a7d0fa50043d121a81a7645f99b32'
assert (q/'category-lib.log').read_bytes()==(q/'category-lib911.log').read_bytes()
assert list(resolved)==list(joint)
assert set(joint)-set(cone)=={'IU921Certificates','IU921TreeValidation'}
assert set(cone)>={'IUMarkedOrbitKechrisLouveauStock','RightCosets','MarkedFinal','IU211Capture'}
assert joint['IU211Capture']['git_blob']=='b2bb65339d2c8fd34f117cc665c3403a2e7bc473'
assert joint['IU911Pullback']['git_blob']=='38402e0bdc27e13f9fc5ec1de36dbcc1446afa30'
assert joint['IU911Structures']['git_blob']=='8adcd60b71081b153bdd3d65259ada021e7d38d7'
assert joint['IU921TypicalConstantSelection']['git_blob']=='61c120a9e1bf17b9fb70cb67b6ebf882d6ef1b8a'
assert joint['IU921TypicalDomain']['git_blob']=='32d1cc2feb89180ebbf020f0d2b9aa6dfc455799'
assert joint['IU211Actions']['git_blob']=='bd8e16b9caeafc985254ea650aaf7c753fe9af13'
aff={cat}
for k,r in a.items():
 if aff&set(r['direct_imports'].split(',')):aff.add(k)
assert len(aff)==26
records=[];objects=[]
for wide,tab in [(False,{k:r for k,r in joint.items() if k not in aff-{cat}}),(True,{k:r for k,r in a.items() if k in aff})]:
 src,folder,log=('sources911','lib911','911') if wide else ('providers','lib','providers')
 for k,r in tab.items():
  p=Path(src,k+'.lean');o=Path(folder,k+'.olean')
  assert sha(p)==r['sha256']==sha(Path('base',r['published_path']))
  assert git('base','rev-parse','HEAD:'+r['published_path'])==r['git_blob']
  rc=(q/log/(k+'.exit')).read_text().strip()
  assert rc=='0' and (q/log/(k+'.sha')).read_text().strip()==sha(o)
  command=(q/log/(k+'.cmd')).read_text().strip()
  assert command==f'lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --root={src} -o {o} {p}'
  raw=q/log/(k+'.log')
  records.append([log,k,r['git_blob'],r['sha256'],sha(o),rc,raw.stat().st_size,sha(raw),command])
  for x in sorted(o.parent.glob(k+'.*')):
   objects.append([str(x),x.stat().st_size,sha(x)])
assert len(records)==183
do_tsv('builds','lane module source_git_blob source_sha256 olean_sha256 exit log_bytes log_sha256 command',records)
do_tsv('objects','path bytes sha256',objects)
for k,row in resolved.items():
 o=Path('combined',k+'.olean')
 assert row['object_sha256']==sha(o) and row['source_blob']==joint[k]['git_blob']
 assert o.resolve()==Path('lib911' if k in aff-{cat} else 'lib',k+'.olean').resolve()
for k in b:
 assert Path('lib921',k+'.olean').resolve()==Path('lib',k+'.olean').resolve()
print('183 source-bound checks including the two header editions. 182 unique provider names.')
for tag in ['setup','category-lib','category-lib911','coimport','compiler','kernel','audit','cone']:
 assert (q/(tag+'.exit')).read_text().strip()=='0'
 print(tag,'exit 0',sha(q/(tag+'.log')))
assert (q/'kernel.log').read_text().strip()=='replaying IU921Printed'
assert (q/'compiler.log').stat().st_size==0
for f in ['input','object']:
 print(cmd('sha256sum','-c',str(q/(f+'.sha256'))))
print('source Git blob',cmd('git','hash-object','src/IU921Printed.lean'))
for p in ['src/IU921Printed.lean','out/IU921Printed.olean']:
 print(p,Path(p).stat().st_size,sha(p))
s=Path('src/IU921Printed.lean').read_text()
assert not re.search(r'\b(axiom|admit|sorry|unsafe|native_decide|extern|implemented_by)\b',s)
audit=(q/'audit.log').read_text()
results=re.findall(r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",audit,re.M)
assert len(results)==22 and [k for k,v in results]==re.findall('^#print axioms (.*)$',(q/'audit.lean').read_text(),re.M)
allowed={'propext','Classical.choice','Quot.sound'}
for k,ls in results:
 assert {x.strip() for x in ls.split(',') if x.strip()}<=allowed
assert set(x.strip() for x in results[-1][1].split(','))==allowed
do_tsv('axioms','declaration axioms',[(k,','.join(x.strip() for x in v.split(','))) for k,v in results])
print(len(results),'named declarations audited',results[-1][0],sorted(allowed))
lines=(q/'cone.log').read_text().splitlines()
imports=[x.split('\t')[1] for x in lines if x.startswith('module\t')]
assert len(imports)==len(set(imports))
assert set(cone)<=set(imports) and set(joint)&set(imports)==set(cone)
paths=list(map(Path,os.environ['LEAN_PATH'].split(':')))
assert paths[:2]==[Path('out').resolve(),Path('combined').resolve()]
rows=[]
for k in imports:
 p=k.replace('.','/')+'.olean'
 files=[d/p for d in paths if (d/p).exists()]
 assert len(files)==1,(k,files)
 o=files[0]
 if k in cone:assert o==paths[1]/p
 elif k=='IU921Printed':assert o==paths[0]/p
 else:assert k.split('.')[0] in {'Aesop','Batteries','ImportGraph','Init','Lake','Lean','LeanSearchClient','Mathlib','Plausible','ProofWidgets','Qq','Std'} and o.parent!=paths[1]
 rows.append([k,os.path.relpath(o),o.stat().st_size,sha(o)])
do_tsv('loaded','module object bytes sha256',rows)
print(len(rows),'unique imported module paths including',len(cone),'public providers and IU921Printed')
print('PASS')
