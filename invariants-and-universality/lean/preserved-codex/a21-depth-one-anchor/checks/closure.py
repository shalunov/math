from pathlib import Path as P
import hashlib,os,subprocess
base=P(__file__).resolve().parent.parent
os.chdir(base)
frozen=base.parent/'Replacement'
nested=base.parent/'Nested'
def sha(p):
 with P(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def git(p):
 b=P(p).read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def tab(p):
 return [row.split('\t') for row in P(p).read_text().splitlines()]
def write(p,rows):
 with P(p).open('w') as out:
  for row in rows:print(*row,sep='\t',file=out)
def manifest(file):
 for line in P(file).read_text().splitlines():
  digest,path=line.split('  ',1)
  assert sha(path)==digest,path
for fn in ['source.sha256','objects.sha256','frozen.sha256']:manifest(fn)
mods=P('modules-order').read_text().splitlines()
donor=(frozen/'modules-order').read_text().splitlines()
new=P('checks/order').read_text().splitlines()
assert mods[:len(donor)]==donor and len(mods)==len(set(mods))==4549
assert len(donor)==4523 and len(new)==11 and set(mods[-11:])==set(new)
ns=mods[len(donor):-len(new)]
assert len(ns)==15 and ns[-1]=='NTNMatch'
sources=tab(frozen/'providers.tsv')
objects=tab(frozen/'provider-objects.tsv')
assert len(sources)==4524 and len(objects)==13472
for idx,m in enumerate(ns,len(donor)+1):
 for out,fn in [(sources,'providers.tsv'),(objects,'provider-objects.tsv')]:
  rows=[row for row in tab(nested/fn) if row[1]==m and row[2]=='nested']
  assert len(rows)==1
  out.append([str(idx)]+rows[0][1:])
pins=tab(frozen/'pins.tsv')
assert pins[-1]==['replacement',sha(frozen/'source.sha256'),'src']
pins[-1][2]='Replacement/src'
pins.append(['nested',sha(nested/'source.sha256'),'Nested/src'])
pins.append(['anchor',sha('source.sha256'),'src'])
write('pins.tsv',pins)
ml=P(os.environ['ML'])
lean=P(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
roots={'spacer':base.parent/'Spacer/src','smooth':base.parent/'IUA21/src','finite':base.parent/'Continuation/src',
       'Mathlib':ml,'Lean':lean/'src/lean','replacement':frozen/'src','anchor':base/'src','nested':nested/'src'}
libs=[base/'verified',*(P(p) for p in os.environ['PROVIDERS'].split(':') if p),lean/'lib/lean']
for i,m in enumerate(mods[-len(new):],len(mods)-len(new)+1):
 src=P('src',m+'.lean');o=P('verified',m+'.olean')
 sources.append([str(i),m,'anchor',src.name,sha(src)])
 objects.append([str(i),m,'anchor',o.name,str(o.stat().st_size),sha(o)])
public=tab(frozen/'public-providers.tsv')
published={row[1]:row for row in public[1:]}
assert len(published)==29
spacer={row[1]:row for row in tab(frozen/'spacer-providers.tsv')[1:]}
records={row[1]:row for folder in (frozen,nested) for row in tab(folder/'lengths.tsv')[1:]}
retained=[tab(frozen/'spacer-providers.tsv')[0]]
prefix='invariants-and-universality/lean/preserved-codex/a21-'
for i,(ordinal,m,tag,filename,h) in enumerate(sources[1:],1):
 assert i==int(ordinal) and mods[i-1]==m
 src=roots.get(tag,ml/'.lake/packages'/tag)/filename
 assert sha(src)==h,m
 if tag in ('smooth','finite','spacer','nested','replacement'):
  o=src.parent.parent/'verified'/(m+'.olean')
  src_id=[git(src),str(src.stat().st_size),h]
  obj_id=[str(o.relative_to(base.parent)),str(o.stat().st_size),sha(o)]
  row=[ordinal,m,str(src.relative_to(base.parent)),src_id[1],src_id[0],h]+obj_id
  if tag in ('nested','replacement'):
   assert records[m][3:]==[src_id[1],h,src_id[0]]+obj_id[1:]
  if tag=='replacement':
   retained.append(row)
  elif tag in ('nested','spacer'):
   if tag=='spacer':
    assert spacer[m]==row
    commit='81910455eceb760572f7b45744f436c0a69ee9cc'
    sub='fresh-spacer'
   else:
    commit='1202e0b7727c81a67ca4be2a1928f6b282210830'
    sub='nested-two-step'
   public.append([ordinal,m,tag,'shalunov/math',commit,prefix+sub+'/src/'+filename]+src_id+obj_id)
  else:
   pub=published[m]
   assert pub[:3]==[ordinal,m,tag] and pub[4]=='e2b1da130e2b93a155780124c37f78d1544f482e'
   assert pub[6:]==src_id+obj_id
assert len(retained)==14 and len(public)==52
assert retained[-1][1]=='BRNames' and retained[-1][4]=='b28fce313c09fa57b70e9cdeeb0d8d16ef48c81e'
assert public[-1][1]=='NTNMatch' and public[-1][6]=='ba1c35bd290975cd6c0c969ead4c41a901bc8ea9'
public[1:]=sorted(public[1:],key=lambda row:int(row[0]))
assert [int(r[0]) for r in public[1:]]==sorted(int(r[0]) for r in public[1:])
write('replacement-providers.tsv',retained)
write('public-providers.tsv',public)
print('PASS verified all 29 IU, 7 Spacer, 13 Replacement and 15 Nested donor sources and objects against local original manifests')
seen=set()
for ordinal,m,tag,path,size,h in objects[1:]:
 assert sources[int(ordinal)][:3]==[ordinal,m,tag]
 ole=m.replace('.','/')+'.olean'
 lib=next(d for d in libs if (d/ole).is_file())
 if tag in ('spacer','finite','smooth','replacement','nested','anchor'):assert lib==roots[tag].parent/'verified'
 obj=lib/path
 assert obj.stat().st_size==int(size) and sha(obj)==h,path
 if path==ole:seen.add(m)
assert seen==set(mods)
write('providers.tsv',sources)
write('provider-objects.tsv',objects)
print('PASS verified all',len(sources)-1,'ordered sources and',len(objects)-1,'object parts')
lengths=[['index','module','lines','source_bytes','source_sha256','source_git_blob','olean_bytes','olean_sha256']]
for i,m in enumerate(new,1):
 p=P('src',m+'.lean');o=P('verified',m+'.olean')
 assert git(p)==subprocess.check_output(['git','hash-object','--no-filters',p],text=True).strip()
 lengths.append([i,m,p.read_bytes().count(b'\n'),p.stat().st_size,sha(p),git(p),o.stat().st_size,sha(o)])
write('lengths.tsv',lengths)
print('PASS',len(new),'new modules',sum(r[2] for r in lengths[1:]),'lines',sum(r[3] for r in lengths[1:]),'bytes')
