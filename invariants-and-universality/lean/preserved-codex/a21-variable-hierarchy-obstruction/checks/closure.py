from pathlib import Path as P
from collections import Counter
import hashlib,os,subprocess,re
os.chdir(P(__file__).resolve().parent.parent)
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def git(p):
 b=P(p).read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def table(p):return [r.split('\t') for r in P(p).read_text().splitlines()]
def write(p,rows):
 with P(p).open('w') as out:
  for r in rows:print(*r,sep='\t',file=out)
def manifest(p):
 pairs=[ln.split('  ',1) for ln in P(p).read_text().splitlines()]
 for h,name in pairs:assert sha(name)==h,name
 return {name:h for h,name in pairs}
src=manifest('source.sha256');obj=manifest('objects.sha256');manifest('frozen.sha256')
old=P('../Scheduled/modules-order').read_text().splitlines()
order=P('checks/order').read_text().splitlines()
mods=P('modules-order').read_text().splitlines()
assert len(mods)==len(set(mods))==4587 and mods[:len(old)]==old
assert len(order)==len(set(order))==28 and [m for m in mods if m in order]==order
assert list(src)==[f'src/{m}.lean' for m in order] and list(obj)==[f'verified/{m}.olean' for m in order]
providers=table('../Scheduled/providers.tsv')
objects=table('../Scheduled/provider-objects.tsv')
more={r[1]:r for r in table('../Spacer/providers.tsv')[1:]}
moreo={r[1]:r for r in table('../Spacer/provider-objects.tsv')[1:]}
assert len(providers)==4548 and len(objects)==13496
assert [r[1] for r in providers[1:]]==old
for i,m in enumerate(mods[len(old):],len(old)+1):
 if m in order:
  providers.append([i,m,'variable',m+'.lean',src['src/'+m+'.lean']])
  o=P('verified',m+'.olean')
  objects.append([i,m,'variable',o.name,o.stat().st_size,obj[str(o)]])
 else:
  assert more[m][2] in ['finite','spacer']
  providers.append([i]+more[m][1:])
  objects.append([i]+moreo[m][1:])
write('providers.tsv',providers);write('provider-objects.tsv',objects)
pins=table('../Scheduled/pins.tsv')
for r in pins:
 if r[0]=='scheduled':r[2]='Scheduled/src'
pins.append(['spacer',sha('../Spacer/source.sha256'),'Spacer/src'])
pins.append(['variable',sha('source.sha256'),'src'])
write('pins.tsv',pins)
roots=dict(scheduled='Scheduled',graded='Graded',smooth='IUA21',finite='Continuation',nested='Nested',spacer='Spacer')
commit=dict(scheduled='d1bcd2cfe349c638cb6708fbb4958cd7e76aa408',graded='dfb67a42caf865aed0f5ac9810dc58f330a0aacb',spacer='81910455eceb760572f7b45744f436c0a69ee9cc')
dirpath=dict(scheduled='a21-scheduled-rosters',graded='a21-graded-configured-roster',spacer='a21-fresh-spacer')
prefix='invariants-and-universality/lean/preserved-codex/'
base=table('../Scheduled/carried-providers.tsv')
orig={r[1]:r for r in base[1:]}
extra={r[1]:r for r in table('../Spacer/public-providers.tsv')[1:]}
allobj={r[1]:r for r in objects[1:]}
mapped=[base[0]]
lengths=[table('../Scheduled/lengths.tsv')[0]]
seen=set()
for i,m,tag,fn,h in providers[1:]:
 assert mods[int(i)-1]==m
 if tag in roots or tag=='variable':
  root=P('../',roots[tag]) if tag in roots else P('.')
  p=root/'src'/fn;o=root/'verified'/(m+'.olean')
  assert fn==m+'.lean' and sha(p)==h
  oi,om,ot,on,osz,oh=allobj[m]
  assert (oi,om,ot,on)==(i,m,tag,o.name) and int(osz)==o.stat().st_size and oh==sha(o)
  deps=re.findall(r'^import (\S+)',p.read_text(),re.M)
  assert all(d in seen for d in deps),(m,deps)
  if tag=='variable':
   assert git(p)==subprocess.check_output(['git','hash-object','--no-filters',str(p)],text=True).strip()
   lengths.append([len(lengths),m,p.read_bytes().count(b'\n'),p.stat().st_size,h,git(p),osz,oh])
  else:
   row=[str(i),m,tag,str(p),str(p.stat().st_size),git(p),h,str(o),str(osz),oh]
   if m in orig:assert orig[m][:10]==row,(m,row,orig[m][:10])
   if tag in commit:
    rv=commit[tag];path=prefix+dirpath[tag]+'/src/'+fn
    meta=next(v for v in table(root/'lengths.tsv') if v[1]==m)
    assert meta[3:]==[row[4],h,row[5],str(osz),oh]
   elif m in orig:rv,path=orig[m][-2:]
   else:
    rv,path=extra[m][4:6]
    assert extra[m][6:9]==[row[5],row[4],h]
   mapped.append(row+['shalunov/math',rv,path])
 seen.add(m)
assert len(mapped)==86 and len(lengths)==29
assert [r[1] for r in lengths[1:]]==order
write('carried-providers.tsv',mapped);write('lengths.tsv',lengths)
for n in ['providers.tsv','provider-objects.tsv','modules-order']:
 assert P(n).read_bytes().startswith(P('../Scheduled',n).read_bytes())
print('PASS',len(providers)-1,'ordered sources,',len(objects)-1,'ordered object parts')
print('PASS literal Scheduled source and object prefix, 85 project provider identities',Counter(r[2] for r in mapped[1:]))
print('PASS',len(order),'new modules',sum(r[2] for r in lengths[1:]),'source lines',sum(r[3] for r in lengths[1:]),'bytes')
print('PASS',lengths[-1])
