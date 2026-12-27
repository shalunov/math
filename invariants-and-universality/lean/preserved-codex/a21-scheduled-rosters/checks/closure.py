from pathlib import Path as P
from collections import Counter
from hashlib import sha256,sha1
import os,re,subprocess
os.chdir(P(__file__).resolve().parent.parent)
def sha(p):return sha256(P(p).read_bytes()).hexdigest()
def git(p):
 b=P(p).read_bytes()
 return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def manifest(p):
 pairs=[ln.split('  ',1) for ln in P(p).read_text().splitlines()]
 for h,name in pairs:assert sha(name)==h,name
 return {name:h for h,name in pairs}
def table(p):return [r.split('\t') for r in P(p).read_text().splitlines()]
def write(p,rows):
 with P(p).open('w') as out:
  for r in rows: print(*r,sep='\t',file=out)
src=manifest('source.sha256');obj=manifest('objects.sha256'); manifest('frozen.sha256')
order=P('checks/order').read_text().splitlines()
mods=P('modules-order').read_text().splitlines()
old=P('../Graded/modules-order').read_text().splitlines()
assert len(mods)==len(set(mods))==4547 and mods[:len(old)]==old
assert len(order)==len(set(order))==13 and mods[len(old):]==order
assert [f'src/{m}.lean' for m in order]==list(src)
assert [f'verified/{m}.olean' for m in order]==list(obj)
assert set(src)=={str(f) for f in P('src').glob('*')}
providers=table('../Graded/providers.tsv')
objects=table('../Graded/provider-objects.tsv')
assert len(providers)==4535 and len(objects)==13483
assert [r[1] for r in providers[1:]]==old
tags=Counter(r[2] for r in providers[1:])
assert tags['smooth']==12 and tags['finite']==10 and tags['nested']==26 and tags['graded']==12
for i,m in enumerate(mods[len(old):],len(old)+1):
 providers.append([i,m,'scheduled',m+'.lean',src['src/'+m+'.lean']])
 o=P('verified',m+'.olean')
 objects.append([i,m,'scheduled',o.name,o.stat().st_size,obj[str(o)]])
write('providers.tsv',providers);write('provider-objects.tsv',objects)
pins=table('../Graded/pins.tsv')
for r in pins:
 if r[0]=='graded':r[2]='Graded/src'
pins.append(['scheduled',sha('source.sha256'),'src'])
write('pins.tsv',pins)
seen={'GRRoster'}
decls=[]
lengths=[['index','module','lines','source_bytes','source_sha256','source_git_blob','olean_bytes','olean_sha256']]
for i,m in enumerate(order,1):
 p=P('src',m+'.lean');o=P('verified',m+'.olean');t=p.read_text()
 assert p.read_bytes().endswith(b'\n') and not re.search(r'\b(axiom|sorry|sorryAx|unsafe|admit|cheat|extern|native_decide|implemented_by|partial|opaque)\b|set_option|^#',t,re.M),m
 deps=re.findall('^import (\\S+)',t,re.M)
 assert deps and all(d in seen and mods.index(d)<mods.index(m) for d in deps)
 seen.add(m)
 ns=[]
 for ln in t.splitlines():
  if ln.startswith('namespace '):ns.append(ln.split()[1])
  if ln.startswith('end '):assert ln.split()[1]==ns.pop()
  if ln.startswith('theorem '):decls.append('.'.join(ns+[ln.split()[1]]))
 assert not ns
 comp=P('receipts/compiler-'+m+'.log').read_text()
 kern=P('receipts/kernel-'+m+'.log').read_text()
 assert comp.endswith('PASS compiler exit 0 '+m+'\n')
 assert kern.endswith('PASS kernel replay from imports exit 0 '+m+'\n')
 assert 'lean --trust=0 -j2 -DwarningAsError=true -o ../verified/'+o.name+' '+p.name in comp
 assert 'Lean (version 4.35.0' in comp and 'warning:' not in comp and 'error:' not in comp
 assert sha(p)+'  '+p.name in comp and sha(p)+'  '+p.name in kern
 assert sha(o)+'  ../'+str(o) in kern and 'replaying '+m in kern
 assert git(p)==subprocess.check_output(['git','hash-object','--no-filters',str(p)],text=True).strip()
 lengths.append([i,m,t.count('\n'),p.stat().st_size,sha(p),git(p),o.stat().st_size,sha(o)])
write('lengths.tsv',lengths)
print('PASS',len(order),'new modules,',sum(r[2] for r in lengths[1:]),'lines and',sum(r[3] for r in lengths[1:]),'bytes')
print('PASS',len(providers)-1,'sources and',len(objects)-1,'object parts in actual import order')
print('PASS',len(decls),'named theorem sources')
assert len(decls)==81
for n in ['providers.tsv','provider-objects.tsv','modules-order']:
 assert P(n).read_bytes().startswith(P('../Graded',n).read_bytes())
print('PASS original provider order and object prefix unchanged')

public=table('../Graded/public-providers.tsv')
assert len(public)==49
mapping=public[:]
frozen={r[1]:r for r in public[1:]}
appl={'smooth':'IUA21','finite':'Continuation','nested':'Nested','graded':'Graded'}
objTable={m:(i,tag,size,h) for i,m,tag,p,size,h in objects[1:] if tag in appl and p==m+'.olean'}
orig={r[1]:r[3:] for r in table('../Graded/lengths.tsv')[1:]}
for i,m,tag,n,h in providers[1:]:
 if tag not in appl:continue
 p=P('../',appl[tag],'src',n)
 assert sha(p)==h
 o=P('../',appl[tag],'verified',m+'.olean')
 oid,otag,size,oh=objTable[m]
 assert oid==i and otag==tag and int(size)==o.stat().st_size and oh==sha(o)
 blob=git(p)
 assert blob==subprocess.check_output(['git','hash-object','--no-filters',p],text=True).strip()
 row=[i,m,tag,str(p),str(p.stat().st_size),blob,h,str(o),size,oh]
 if tag=='graded':
  assert orig[m]==[str(p.stat().st_size),h,blob,size,oh]
  mapping.append(row+['retained-Graded',sha('../Graded/SHA256SUMS'),'Graded/src/'+n])
 else:
  assert row==frozen[m][:10]
assert len(mapping)==61 and mapping[-1][5]=='2ef12fe5c3304f5c4048d995874342570b89386f'
assert [r[1] for r in mapping[1:]]==[r[1] for r in providers[1:] if r[2] in appl]
write('carried-providers.tsv',mapping)
assert P('carried-providers.tsv').read_bytes().startswith(P('../Graded/public-providers.tsv').read_bytes())
print('PASS Git blobs, SHA-256 and objects for 48 published and 12 original retained graded application providers')
