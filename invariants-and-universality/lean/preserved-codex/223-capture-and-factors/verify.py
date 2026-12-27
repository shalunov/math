"""Read retained files and logs only. Regenerate indices in actual223. No Lean invocation."""
import csv,hashlib,re,zipfile,subprocess
from pathlib import Path as P
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def git(b):return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
def rows(f):return list(csv.DictReader(P(f).read_text().splitlines(),delimiter='\t'))
def write(f,cols,rs):
 with open(f,'w',newline='') as out:
  w=csv.writer(out,delimiter='\t',lineterminator='\n'); w.writerow(cols);w.writerows(rs)
def seal(p):
 for a in (p/'SHA256SUMS').read_text().splitlines():
  digest,f=a.split('  ',1)
  assert sha(p/f)==digest,f
 print('original manifest',p,len((p/'SHA256SUMS').read_text().splitlines()),'OK')
fo=P('../fo223'); jo=P('../joined223')
old='7ff72697aff0e2998699fa9f189f2d646bd342c44072149c15cfcb1625110a0e'
prev='0ed570b4719c4b1779498785e86ad2f5beca47850c1e3757c7ce0aca049dab26'
for p,d in [(fo,old),(jo,prev)]:
 seal(p)
 z,=p.glob('*.zip')
 assert sha(z)==d
 with zipfile.ZipFile(z) as archive:
  assert archive.testzip() is None
  for f in archive.namelist():
   if not f.endswith('/'):assert (p/f).read_bytes()==archive.read(f),f
 print('retained archive',z,d,'all entries exact')
zero='869ad6190eb84223042a6e204229538d9b11579d'
sec='082f722bd84b865e5b8c0d35954bdfde9fcadc5e'
tex='6fcbf322f7427c66d562949b1380a8b2cf5c36c9'
mat='56a005855ea17e0b0958f73ec801ae140b0a1679'
assert subprocess.check_output(['git','-C','../.lake/packages/mathlib','rev-parse','HEAD']).decode().strip()==mat
paper=subprocess.check_output(['git','-C','../src','show',tex+':invariants-and-universality/Source/Least-Supports.tex'])
assert git(paper)=='cc5914632bfe63be2cff27afa98e0d1dbfe70de7'
print('manuscript',tex,git(paper),'mathlib',mat)
ds=rows('pins/modules.tsv')[:113]
ps=rows(jo/'donor/PORTABLE-SOURCE-ORDER.tsv')[:112]
jn=rows(jo/'SOURCE-ORDER.tsv')
man={}; links={}; checks=[]
def add(p,role,id,path,source=None,obj=None,blob=None):
 m=p.stem
 assert m not in man,m
 raw=p.read_bytes()
 o=p.with_suffix('.olean')
 imports=re.findall(r'^import (\w+)$',raw.decode(),re.M)
 assert len(imports)==len(re.findall(r'^import\s',raw.decode(),re.M)),m
 assert all(x in man or x=="Lean" for x in imports),(m,imports)
 links[m]=imports
 assert not source or source==sha(p),m
 assert not obj or obj==sha(o),m
 assert not blob or blob==git(raw),m
 man[m]=(m,role,id,path,str(p),len(raw),git(raw),sha(p),','.join(imports),str(o),sha(o))
def logs(base,m,prev=False):
 f=base/(m+'.strict'); g=base/(m+'.kernel')
 a=f.read_text(); b=g.read_text()
 for d in [man[m][7],man[m][-1]]:
  assert d in a and d in b,(m,d)
 assert 'leanchecker -v '+m in b and 'replaying '+m in b and 'kernel exit 0' in b,m
 assert '-t0' in a and '-DwarningAsError=true' in a and '-DautoImplicit=false' in a and 'compiler exit 0' in a,m
 if not prev:
  assert 'Lean (version 4.35.0' in a and 'warning:' not in a and 'error:' not in a
  assert man[m][6] in a,m
 checks.append((m,'retained' if prev else 'fresh',man[m][7],man[m][-1],f,sha(f),g,sha(g)))
for i,d in enumerate(ds):
 m=d['module'];p=[fo/'lib',jo/'lib',P('lib')][int(i>=51)+int(i>=104)]/(m+'.lean')
 rev=d['commit'];path=d['repository_path']
 if i<112:
  assert all(d[k]==ps[i][k] for k in ('module','git_blob','sha256','object_sha256')),m
 if i>=104 and i<112:
  path=ps[i]['canonical_source']; assert rev==sec
  assert p.read_bytes()==(jo/'donor'/p.name).read_bytes()
 if i==112:
  assert m=='IU222ZeroOne'
  rev=zero;path='invariants-and-universality/lean/preserved-codex/222-zero-one-ad/'+p.name
  assert sha(p)=='21e28700702179904895f4226abdc2944e698c9bbf403f3a81433534383d904a'
 assert len(rev)==40 and path!='-'
 add(p,'public',rev,path,d['sha256'],d['object_sha256'],d['git_blob'])
 assert d['direct_imports']==man[m][8]
 if i>=104:
  logs(jo/'donor/logs' if i<112 else P('pins/logs'),m,True)
  s=P('logs/'+m+'.import').read_text()
  assert d['sha256'] in s and d['object_sha256'] in s
print('113 public pins, 112 retained matches, 9 import objects and supplier receipts OK')
for i,d in enumerate(jn[104:134]):
 base,ident=(fo,old) if i<15 else (jo,prev)
 m=d['module']; p=base/d['path']
 add(p,'original',ident,d['path'],d['sha256'],d['object_sha256'],d['git_blob'])
 logs(base/'receipts',m,True)
print('30 original sources, objects and strict/kernel receipt pairs OK')
order=P('order.txt').read_text().split()+P('factors-order.txt').read_text().split()
for m in order+['S223CaptureAudit','S223Audit','S223FactorsAudit']:
 p=P('src/'+m+'.lean')
 if m=='J223Internal':
  assert p.read_bytes()==(jo/'join'/p.name).read_bytes()
  add(p,'original join',prev,'join/'+p.name)
 else:add(p,'audit' if m.endswith('Audit') else 'new','local',str(p))
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide)\b',p.read_text()),m
 logs(P('receipts'),m)
for m in ['S223CaptureAudit','S223Audit','S223FactorsAudit']:
 a=P('receipts/'+m+'.strict').read_text()
 ns=re.findall(r'^#print axioms (.+)$',P('src/'+m+'.lean').read_text(),re.M)
 assert all(d['declaration'] in ns for d in rows(m+'-declarations.tsv'))
 for n in ns:
  matches=re.findall("^'"+re.escape(n)+"' (.+)$",a,re.M)
  assert len(matches)==ns.count(n) and len(set(matches))==1 and matches[0] in ['depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]','depends on axioms: [propext, Quot.sound.{u}]','does not depend on any axioms'],(n,matches)
 P('receipts/'+m+'.axioms').write_text(''.join(l+'\n' for l in a.splitlines() if l.startswith("'") and 'axioms' in l))
 print(m,len(ns),len(set(ns)),'total and distinct named checks, standard axioms only')
def closure(target):
 collect=set()
 def visit(m):
  if m=="Lean" or m in collect:return
  for n in links[m]:visit(n)
  collect.add(m)
 visit(target)
 return collect
fields='module role revision_or_archive_sha256 upstream_source local_source bytes git_blob sha256 imports local_object object_sha256'.split()
for target,name in [('S223CaptureAudit','CAPTURE-ORDER.tsv'),('S223Audit','RESULT-ORDER.tsv'),('S223FactorsAudit','FACTORS-ORDER.tsv'),(None,'SOURCE-ORDER.tsv')]:
 ids=closure(target) if target else set(man)
 write(name,fields,[v for k,v in man.items() if k in ids])
 print(name,len(ids),'modules',sum(man[k][1]=='public' for k in ids),'public')
 if target=='S223CaptureAudit':assert all(man[k][1]=='public' or k.startswith('S223') for k in ids)
assert len(man)==174
assert closure('S223Audit')|closure('S223CaptureAudit')|closure('S223FactorsAudit')==set(man)
write('RECEIPTS.tsv','module status source_sha256 object_sha256 strict strict_sha256 kernel kernel_sha256'.split(),checks)
print('verified',len(checks),'named compiler and kernel pairs,',sum(c[1]=='fresh' for c in checks),'fresh')
print('new proof source bytes',sum(v[5] for v in man.values() if v[1]=='new'))
