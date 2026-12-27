from pathlib import Path
import hashlib, re,os,csv,sys
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
def lines(p):return Path(p).read_text().splitlines()
def record(p,items):
 t=''.join(i+'\n' for i in items)
 if write: Path(p).write_text(t)
 else:assert Path(p).read_text()==t,p
write=sys.argv[1:]==['--record']
base,tree,outer,public=[Path(os.environ[x]) for x in ['BASE','TREE','OUTER','PUBLIC']]
old=list(csv.DictReader((outer/'complete-closure.tsv').read_text().splitlines(),delimiter='\t'))
assert len(old)==152
allfiles={}
index={}; pathlist={}; new={p.stem:p for p in sorted(Path('src').glob('*.lean'))}
for j,r in enumerate(old):
 m=r['module'];root,d=('BASE',base) if j<113 else ('TREE',tree) if j<130 else ('OUTER',outer)
 f=d/r['local'];b=f.read_bytes();assert r['sha256']==sha(b) and blob(b)==r['git_blob'],m
 allfiles[m]=f;pathlist[m]=root+'/'+r['local'];index[m]=(r['commit'],r['repository_path'])
pins={}
for l in lines('stock-pins.tsv'):
 m,r,p,h,s,o=l.split('\t');assert m not in allfiles
 f=public/(m+'.lean');b=f.read_bytes();assert blob(b)==h and sha(b)==s,m
 pins[m]=o; allfiles[m]=f;index[m]=(r,p);pathlist[m]='PUBLIC/'+m+'.lean'
assert len(pins)==110 and not set(new)&set(allfiles)
allfiles.update(new)
deps={};edges=['module\tline\timport\tkind'];stock=set();depset=set()
for m,f in allfiles.items():
 deps[m]=[]
 for i,a in enumerate(lines(f),1):
  mt=re.search(r'^(?:(?:public|private|protected|meta|all) )*import (?:(?:public|private|protected|meta|all) )*(\S+)',a)
  if not mt:continue
  d=mt[1]; deps[m].append(d)
  if d in allfiles:depset.add(d); k='new' if d in new else 'public' if d in pins else 'original'
  else:
   assert d.split('.')[0] in ['Mathlib','Lean','Aesop','Qq','Std','Batteries'],(d,m)
   stock.add(d);k='stock'
  edges.append(f'{m}\t{i}\t{d}\t{k}')
order=[];roots=[];defs=[];baseline=[];objects=[];sources=[]
def visit(m):
 if m in order or m in stock:return
 for d in deps[m]:visit(d)
 order.append(m)
for m in list(allfiles)[:262]+lines("checked-list"):visit(m)
for m in allfiles:visit(m)
mods=[m for m in order if m in new]
term=[m for m in mods if m not in depset]
record('modules',mods);record('order',order);record('all-imports.tsv',edges);record('all-stock-roots',sorted(stock))
rows=['module\tlocal\tbytes\tsha256\tcommit\tgit_blob\trepository_path\tdirect_imports']
dirs=[Path(x) for x in os.environ['VERIFIED_PROVIDERS'].split(':')]
for m in order:
 f=allfiles[m];b=f.read_bytes()
 rev,repo=index.get(m,('-','-'));rows.append('\t'.join([m,pathlist.get(m,str(f)),str(len(b)),sha(b),rev,blob(b),repo,','.join(deps[m])]))
 osrc=[d/(m.replace('.','/')+'.olean') for d in dirs]
 hit=[d for d in osrc if d.exists()]
 if m not in new:
  assert len(hit)==1,m
  ob=hit[0].read_bytes()
  if m in pins:assert pins[m]==sha(ob),m
  objects.append(f'{m}\t{sha(b)}\t{len(ob)}\t{sha(ob)}');continue
 assert not hit
 ns=[]
 sources.append(f'{sha(b)}  {f}')
 for l in lines(f):
  if l.startswith('namespace '):ns.append(l.split()[1])
  if l.startswith('end '):assert ns.pop()==l.split()[1],m
  if l.startswith(('theorem ','def ','abbrev ','structure ')):
   name='.'.join(ns+[l.split()[1].split('(')[0]])
   (roots if l.startswith('theorem ') else defs).append(name)
 assert not ns
record('complete-closure.tsv',rows);record('providers.tsv',['module\tsource_sha256\tobject_bytes\tobject_sha256']+objects)
record('sources.sha256',sources);record('terminals',term)
record('Audit.lean',['import '+m for m in term]+['#check '+n for n in roots+defs]+['#print axioms '+n for n in roots+defs])
print('PASS',len(old),'original,',len(pins),'additional unchanged provider source/object pairs,',len(mods),'new modules,',len(roots),'named theorems,',len(defs),'definitions and structures,',sum(f.stat().st_size for f in new.values()),'new source bytes')
print('PASS',len(order),'modules,',len(edges)-1,'imports,',len(stock),'stock roots,',len(term),'terminals')
