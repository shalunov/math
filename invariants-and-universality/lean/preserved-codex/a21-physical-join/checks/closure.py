from pathlib import Path as P
import hashlib,os,subprocess
base=P(__file__).resolve().parent.parent
os.chdir(base)
frozen=base.parent/'Projected'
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
assert mods[:len(donor)]==donor and len(mods)==len(set(mods))==4575
assert len(donor)==4574 and new==['PJPhysical'] and mods[-1:]==new
assert donor[-1]=='PTProjected' and mods[-1]=='PJPhysical'
sources=tab(frozen/'providers.tsv')
objects=tab(frozen/'provider-objects.tsv')
assert len(sources)==4575 and len(objects)==13523
pins=tab(frozen/'pins.tsv')
assert pins[-1]==['projected',sha(frozen/'source.sha256'),'src']
pins[-1][2]='Projected/src'
pins.append(['physicaljoin',sha('source.sha256'),'src'])
write('pins.tsv',pins)
ml=P(os.environ['ML'])
lean=P(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
roots={'spacer':base.parent/'Spacer/src','smooth':base.parent/'IUA21/src','finite':base.parent/'Continuation/src',
       'Mathlib':ml,'Lean':lean/'src/lean','replacement':base.parent/'Replacement/src','anchor':base.parent/'Anchor/src',
       'fine':base.parent/'FineAnchor/src','identity':base.parent/'SeedIdentity/src','projected':frozen/'src','physicaljoin':base/'src','nested':nested/'src'}
libs=[base/'verified',*(P(p) for p in os.environ['PROVIDERS'].split(':') if p),lean/'lib/lean']
for i,m in enumerate(mods[-len(new):],len(donor)+1):
 src=P('src',m+'.lean');o=P('verified',m+'.olean')
 sources.append([str(i),m,'physicaljoin',src.name,sha(src)])
 objects.append([str(i),m,'physicaljoin',o.name,str(o.stat().st_size),sha(o)])
public=tab(frozen/'public-providers.tsv')
published={row[1]:row for row in public[1:]}
assert len(published)==64
anchors=tab(frozen/'carry-providers.tsv')
anchor={row[1]:row for row in anchors[1:]}
records={row[1]:row for row in tab(frozen/'lengths.tsv')[1:]}
retained=[anchors[0]]
for i,(ordinal,m,tag,filename,h) in enumerate(sources[1:],1):
 assert i==int(ordinal) and mods[i-1]==m
 src=roots.get(tag,ml/'.lake/packages'/tag)/filename
 assert sha(src)==h,m
 if tag in ('smooth','finite','spacer','nested','replacement','anchor','fine','identity','projected'):
  o=src.parent.parent/'verified'/(m+'.olean')
  src_id=[git(src),str(src.stat().st_size),h]
  obj_id=[str(o.relative_to(base.parent)),str(o.stat().st_size),sha(o)]
  row=[ordinal,m,str(src.relative_to(base.parent)),src_id[1],src_id[0],h]+obj_id
  if tag=='projected':
   assert records[m][3:]==[src_id[1],h,src_id[0]]+obj_id[1:]
   retained.append(row)
  elif tag in ('anchor','fine','identity'):
   assert anchor[m]==row
   retained.append(row)
  else:
   pub=published[m]
   assert pub[:3]==[ordinal,m,tag] and pub[6:]==src_id+obj_id
assert len(retained)==37 and len(public)==65
assert retained[:25]==anchors
assert retained[-1][1]=='PTProjected' and retained[-1][4]=='8a455fabeff87d58e35300dc8c4f30c8777bc87d'
assert retained[24][1]=='SILabels' and retained[24][4]=='2ec1f9cb4be7343206cde4078a4a695496ee66ec'
assert retained[21][1]=='FAAnchor' and retained[21][4]=='bb5b836607951a36122f7a2d09fb6085d23fd9df'
assert published['BRNames'][6]=='b28fce313c09fa57b70e9cdeeb0d8d16ef48c81e'
write('carry-providers.tsv',retained)
write('public-providers.tsv',public)
decoder=ml/'Mathlib/Logic/Equiv/List.lean'
assert git(decoder)=='225de2132310bfac3c23f447f724356a619ac13c'
assert sources[2701][1:] == ['Mathlib.Logic.Equiv.List','Mathlib','Mathlib/Logic/Equiv/List.lean',sha(decoder)]
print('PASS decoder',git(decoder),sha(decoder))
print('PASS 29 IU, 7 Spacer, 13 Replacement, 15 Nested, 11 Anchor, 10 FineAnchor, 3 SeedIdentity and 12 Projected verified sources and objects')
pairing=ml/'Mathlib/Data/Nat/Pairing.lean'
assert git(pairing)=='7c13116da19d6eab136cc910cc38fc07b1205cad'
assert sources[2695][1:]==['Mathlib.Data.Nat.Pairing','Mathlib','Mathlib/Data/Nat/Pairing.lean',sha(pairing)]
print('PASS pairing',git(pairing),sha(pairing))
seen=set()
for ordinal,m,tag,path,size,h in objects[1:]:
 assert sources[int(ordinal)][:3]==[ordinal,m,tag]
 ole=m.replace('.','/')+'.olean'
 lib=next(d for d in libs if (d/ole).is_file())
 if tag in ('spacer','finite','smooth','replacement','nested','anchor','fine','identity','projected','physicaljoin'):assert lib==roots[tag].parent/'verified'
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
