from pathlib import Path as P
import hashlib,os,subprocess
base=P(__file__).resolve().parent.parent
os.chdir(base)
frozen=base.parent/'Spacer'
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
assert mods[:len(donor)]==donor and len(mods)==len(set(mods))==4523
assert set(mods[len(donor):])==set(new) and len(new)==13
sources=tab(frozen/'providers.tsv')
objects=tab(frozen/'provider-objects.tsv')
assert len(sources)==4511 and len(objects)==13459
pins=tab(frozen/'pins.tsv')
assert pins[-1]==['spacer',sha(frozen/'source.sha256'),'src']
pins[-1][2]='Spacer/src'
pins.append(['replacement',sha('source.sha256'),'src'])
write('pins.tsv',pins)
ml=P(os.environ['ML'])
lean=P(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
roots={'spacer':frozen/'src','smooth':base.parent/'IUA21/src','finite':base.parent/'Continuation/src',
       'Mathlib':ml,'Lean':lean/'src/lean','replacement':base/'src'}
libs=[base/'verified',*(P(p) for p in os.environ['PROVIDERS'].split(':') if p),lean/'lib/lean']
for i,m in enumerate(mods[len(donor):],len(donor)+1):
 p=P('src',m+'.lean');o=P('verified',m+'.olean')
 sources.append([str(i),m,'replacement',p.name,sha(p)])
 objects.append([str(i),m,'replacement',o.name,str(o.stat().st_size),sha(o)])
public=tab(frozen/'public-providers.tsv')
published={row[1]:row for row in public[1:]}
assert len(published)==29
retained=[['import_ordinal','module','source_path','source_bytes','source_git_blob','source_sha256','object_path','object_bytes','object_sha256']]
for i,(ordinal,m,tag,filename,h) in enumerate(sources[1:],1):
 assert i==int(ordinal) and mods[i-1]==m
 src=roots.get(tag,ml/'.lake/packages'/tag)/filename
 assert sha(src)==h,m
 if tag in ('smooth','finite','spacer'):
  o=src.parent.parent/'verified'/(m+'.olean')
  if tag=='spacer':
   retained.append([i,m,str(src.relative_to(base.parent)),src.stat().st_size,git(src),h,str(o.relative_to(base.parent)),o.stat().st_size,sha(o)])
  else:
   pub=published[m]
   assert pub[:3]==[ordinal,m,tag] and pub[4]=='e2b1da130e2b93a155780124c37f78d1544f482e'
   assert pub[6:]==[git(src),str(src.stat().st_size),h,str(o.relative_to(base.parent)),str(o.stat().st_size),sha(o)]
assert len(retained)==8
assert retained[-1][1]=='FSNames' and retained[-1][4]=='cd286b69636d4998d3387284445d2d804e2cd05d'
write('spacer-providers.tsv',retained)
write('public-providers.tsv',public)
print('PASS verified 29 published IU and seven unchanged fresh-spacer provider sources and objects')
seen=set()
for ordinal,m,tag,path,size,h in objects[1:]:
 assert sources[int(ordinal)][:3]==[ordinal,m,tag]
 ole=m.replace('.','/')+'.olean'
 lib=next(d for d in libs if (d/ole).is_file())
 if tag in ('spacer','finite','smooth','replacement'):assert lib==roots[tag].parent/'verified'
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
