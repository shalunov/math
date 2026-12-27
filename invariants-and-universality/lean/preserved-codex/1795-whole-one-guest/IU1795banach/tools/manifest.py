import csv,re,hashlib,subprocess,json
from pathlib import Path as P
from collections import Counter
def sha(f):return hashlib.sha256(P(f).read_bytes()).hexdigest()
def blob(f):
 b=P(f).read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def tsv(p):return list(csv.DictReader(open(p),delimiter='\t'))
def write(p,l):
 P(p).write_text(''.join('\t'.join(map(str,row))+'\n' for row in l))
def git(p):return subprocess.check_output(['git','-C',p,'rev-parse','HEAD']).decode().strip()
new=P('order').read_text().splitlines()+['BanachAudit1795']
observed={m:(P(p),list(dict.fromkeys(i.split(','))) if i else []) for m,p,i in csv.reader(open('manifests/observed.tsv'),delimiter='\t')}
order={}
def visit(m):
 if m in order:return
 for i in observed[m][1]:visit(i)
 order[m]=observed[m]
visit('BanachAudit1795');assert order.keys()==observed.keys()
assert len(order)>=3986+len(new)
print('observed',len(order),flush=True)
old=P('../IU1795norm')
oldrows=tsv(old/'manifests/ordered.tsv')[:-1]
oldolean={r['module']:r['observed_olean_sha256'] for r in tsv(old/'manifests/closure.tsv')}
original=(old/'order').read_text().splitlines()
assert [r['module'] for r in oldrows[-len(original):]]==original
sources={}
for row in oldrows:
 m=row['module']
 assert sha(order[m][0])==oldolean[m]
 pin,path,b=row['commit'],row['public_path'],row['git_blob']
 if m in original:
  assert pin=='-' and blob(old/row['source'])==b
 sources[m]=(path,row['sha256'],b,pin)
assert len(sources)==len(oldrows)
assert sources['CanonicalFold1795'][2]=='527984f66128b9ea7bb6365f50585b7e074f3b1b'
assert sources['SameExtension1795'][2]=='4e7a37bba196a64eac165a103140d9b3436580dc'
assert sources['OrdinaryArity1794'][2]=='7aa44a0098983f41ee7e895a6bf0c7b7e2f92fda'
extra=['ClarksonCompletion']
sources['ClarksonCompletion']=('invariants-and-universality/lean/preserved-codex/1795-scoped/src/ClarksonCompletion.lean','4276547f2ab24299c08fd86da336fbad61ee0a14b2d48fd0b6e9e44a387fa604','3651e8c63f19f3fdc1ac19ad6fd3696ddc179a1f','20c85d4946d403a572a096174cfb6f3b859b6839')
assert sources['OrdinaryBankObstruction1795'][2]=='f1da5c168c62152ef96e8326f74239dac9f3500b'
assert sources['PrimeSupports1795'][2]=='27ac07a9971b9c38eb60c934b807b48c53284a1d'
assert sources['RowEnergy1795'][2]=='133ecc60119e0674b98ed1da58a5eea09e33b0a3'
assert sources['LegalPieces1795'][2]=='546163acf943f272d7c5f46b99c821d14237ea0e'
assert sources['PrimeRowSums1795'][2]=='c5c91cfddb0e5be80c9f5fbf11e02d3b4f478d17'
assert sources['OneArityImages1795'][2]=='e66145719e9058840a62cdaca27fc8d40730e262'
assert sources['OrdinaryWeight1795'][2:]==('791c34a57cf1bf7aa310bfcba012761eac2378f8','219e985270603989ec2dcc725c279e78347fa0d3')
for stem in ['Word','DecoderGraph','OrdinaryAxes','Clock']:
 assert sources[stem+'1795'][3]=='4a5d9b0a825cd36d8dd1ce72f64f31d5d104c701'
prior=b"".join((old/'src'/(m+'.lean')).read_bytes() for m in original)
assert len(prior)==19257 and hashlib.sha256(prior).hexdigest()=='7cb52fc1af1a259fa8a3d2f53ba71f7082299fb10920f831ccf1f9a0e3b318dd'
mathlib=P('@ORIGINAL_BUILD_ROOT@/mathlib');mp=git(mathlib)
assert mp=='56a005855ea17e0b0958f73ec801ae140b0a1679'
pmap={'mathlib':mp,'lean':'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'}
for d in json.load(open(mathlib/'lake-manifest.json'))['packages']:
 assert git(mathlib/'.lake/packages'/d['name'])==d['rev']
 pmap[d['name']]=d['rev']
P('receipts/versions.log').write_text(subprocess.check_output(['lean','--version']).decode()+''.join(k+'\t'+v+'\n' for k,v in pmap.items()))
allRows=[('index','module','package','source','pin','source_sha256','observed_olean_sha256','imports')]
rows=[('module','role','source','commit','public_path','git_blob','sha256','imports')]
compiled=[('module','source_sha256','olean_sha256','strict_exit','kernel_exit','strict_log_sha256','kernel_log_sha256')]
inputs={}
providers={}
for m,(p,imps) in order.items():
 if '/lib/lean/' in str(p):
  root,rel=str(p).split('/lib/lean/')
  if root.startswith('@ORIGINAL_BUILD_ROOT@/lean-'):
   pkg='lean';f=P(root,'src/lean')
   if rel.startswith('Lake/'):f=f/'lake'
  else:
   f=P(root.removesuffix('/.lake/build'));pkg=f.name
  s=(f/rel).with_suffix('.lean')
  assert s.is_file(),s
  rel=('src/lean/'+('lake/' if rel.startswith('Lake/') else '') if pkg=='lean' else '')+str(s.relative_to(f))
  h=sha(s);pin=pmap[pkg]
 else:
  s=p.with_suffix('.lean');h=sha(s)
  if m in new:
   role='check' if m.startswith('BanachAudit') else 'new'
   rel=('checks/' if role=='check' else 'src/')+s.name
   assert P(rel).read_bytes()==s.read_bytes()
   assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b',re.sub(r'/--.*?-/','',s.read_text(),flags=re.S))
   pin=repo='-'
   f=P('receipts',m+'.strict.log');k=P('receipts',m+'.kernel.log')
   assert f.read_text().startswith('+ lean -t0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false ') and f.read_text().endswith('exit 0\n') and not re.search('error:|warning:',f.read_text())
   assert k.read_text()==f'leanchecker --verbose {m}\nreplaying {m}\nexit 0\n'
   compiled.append([m,h,sha(p),0,0,sha(f),sha(k)])
  else:
   role='public'
   repo,hh,b,pin=sources[m];assert h==hh and blob(s)==b
   rel=str(s.resolve())
   if pin=='-':
    role='retained';rel=str(s.resolve().parent.parent/'src'/s.name);assert sha(rel)==h
   else:providers[rel]=str(s.resolve())
  pkg='project'
  imports=re.findall(r'^(?:public )?import +([\w.]+)',s.read_text(),re.M)
  assert imports==[x for x in imps if x!='Init'],(m,imports,imps)
  rows.append([m,role,rel,pin,repo,blob(s),h,','.join(imports)])
 allRows.append([len(allRows),m,pkg,rel,pin,h,sha(p),','.join(imps)])
assert len(compiled)==len(new)+1 and len(providers)==230
write('manifests/closure.tsv',allRows)
write('manifests/source-order.tsv',rows)
write('receipts/compiled.tsv',compiled)
print('all',len(allRows)-1,'project',len(rows)-1,'providers',len(providers),'imports',Counter(r[3] for r in rows[1:]))
names=[l.split()[-1] for l in P('checks/BanachAudit1795.lean').read_text().splitlines() if l.startswith('#print axioms')]
d=tsv('manifests/delta.tsv')
assert names==[r['name'] for r in d]
log=P('receipts/BanachAudit1795.strict.log').read_text()
ax=[['name','dependencies']]
for n in names:
 match=re.search("'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
 if match:
  deps=[x.strip() for x in match[1].split(',')]
  assert set(deps)<={'propext','Classical.choice','Quot.sound'}
 else:
  assert "'"+n+"' does not depend on any axioms" in log,n
  deps=[]
 ax.append([n,','.join(deps) or 'none'])
write('receipts/axioms.tsv',ax)
for m in new[:-1]:
 module=[v for r,v in zip(d,ax[1:]) if r['source']=='src/'+m+'.lean']
 assert module
 write('receipts/'+m+'.axioms.tsv',[ax[0]]+module)
assert len(ax)==1+len(d) and names[-1]=='IU1795.Ordinary.Banach.complete_analytic_17_9_5'
print('axioms',Counter(x[1] for x in ax[1:]),'new',len(d),'theorems',sum(r['kind']=='theorem' for r in d))
printfile=P('@ORIGINAL_BUILD_ROOT@/print.tex')
assert blob(printfile)=='3405598aa5649ec089a6998847d2ebdaf4b58f4c'
write('manifests/print.tsv',[('commit','path','sha256','git_blob','lines'),('6fcbf322f7427c66d562949b1380a8b2cf5c36c9','invariants-and-universality/Source/Boundary-of-Universality.tex',sha(printfile),blob(printfile),'5721-5801')])

full=[r[0] for r in rows[1:]]
needed=[r['module'] for r in oldrows]+extra+new
assert set(full)==set(needed) and len(full)==len(needed)
for m in needed:
 for i in order[m][1]:
  assert i not in needed or needed.index(i)<needed.index(m)
write('manifests/ordered.tsv',[rows[0]]+sorted(rows[1:],key=lambda r:needed.index(r[0])))
def digest(label,files):
 b=b''.join(P(f).read_bytes() for f in files)
 return [label,len(files),len(b),hashlib.sha256(b).hexdigest()]
write('manifests/sources.tsv',[['scope','files','bytes','sha256'],
 digest('unchanged spine',[old/'src'/(m+'.lean') for m in original]),
 digest('new proofs',['src/'+m+'.lean' for m in new[:-1]]),
 digest('new proofs and audit',[order[m][0].with_suffix('.lean') for m in new]),
 digest('all project sources',[order[m][0].with_suffix('.lean') for m in needed])])
print(P('manifests/sources.tsv').read_text())
