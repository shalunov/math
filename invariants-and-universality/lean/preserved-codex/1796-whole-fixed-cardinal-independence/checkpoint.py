from pathlib import Path
import re,hashlib,csv
sha=lambda x: hashlib.sha256(x.read_bytes()).hexdigest()
def blob(x):
 data=x.read_bytes()
 return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()
def tsv(p,rows):
 p.write_text(''.join('\t'.join(map(str,z))+'\n' for z in rows))
h=Path('@ORIGINAL_WORKSPACE_ROOT@/Histories1796')
m=Path('manifest')
r=Path('receipts')
ext='a2c5d08670ae518da686e5ed02f67914332945e6068207f8230375384f0905fd'
assert sha(h/'SHA256SUMS')==ext
mods={t['module']:t for t in csv.DictReader((h/'manifest/import-order.tsv').open(),delimiter='\t')}
if (m/'whole-order.tsv').is_file():
 mods={t['module']:dict(t,provider=t['origin']) for t in csv.DictReader((m/'whole-order.tsv').open(),delimiter='\t') if t['origin']!='new'}
tsv(m/'external.tsv',[['external_path','sha256']]+[[x,sha(x)] for x in [h/'SHA256SUMS',h/'env',h/'gch-env',h/'top-env',*sorted((h/'manifest').glob('*.tsv'))]])
(m/'pins.tsv').write_text((h/'manifest/pins.tsv').read_text()+'Histories1796\t'+ext+'\tretained SHA256SUMS, private V0 zip sha256 340eea48cf4324273242019d7a908432e4276d462405bc93404fcc06f3d7bbbc\n')
src=[['module','kind','path','git_blob','bytes','lines','source_sha256','local_object','object_bytes','object_sha256','direct_imports']]
checks=[['module','source_sha256','object_sha256','strict_log','strict_bytes','strict_sha256','strict_exit','kernel_log','kernel_bytes','kernel_sha256','kernel_exit']]
axs=[['audit','theorem','result']]
for o in sorted(Path('objects').glob('*.olean'),key=lambda x:x.stat().st_mtime_ns):
 a=o.stem
 p=Path('src',a+'.lean')
 l=Path('logs',a+'.log')
 k=Path('logs',a+'.kernel')
 assert l.read_text().endswith('exit 0\n') and k.read_text().endswith('replaying '+a+'\nexit 0\n')
 t=p.read_text()
 assert not re.search(r'\b(sorry|admit|unsafe|partial)\b',t)
 deps=re.findall(r'^import (\w+)',t,re.M)
 assert all(i in mods or i=='Lean' for i in deps)
 mods[a]=1
 src.append([a,'audit' if a.startswith('Audit') else 'proof',p,blob(p),p.stat().st_size,len(t.splitlines()),sha(p),o,o.stat().st_size,sha(o),','.join(deps)])
 checks.append([a,sha(p),sha(o),l,l.stat().st_size,sha(l),0,k,k.stat().st_size,sha(k),0])
 if a.startswith('Audit'):
  assert 'Axiom audit passed' in l.read_text()
  for b,c in re.findall(r"^'([^']+)' (.+)$",l.read_text(),re.M):axs.append([a,b,c])
if any(x[0]=='Shkarin1796' for x in src):
 covered={}
 expected=set()
 for a,t,p,*_ in src[1:]:
  text=p.read_text()
  if t=='proof':
   prefix='AxisField.' if a=='RealLineGroup1796' else ''
   for th in re.findall(r'^theorem ([a-zA-Z0-9_.]+)',text,re.M):expected.add('IU1796.Lower.'+prefix+th)
  else:
   log=Path('logs',a+'.log').read_text()
   assert 'Trust level 0' in log
   for target in set(re.findall(r'^Checked (\w+) ',log,re.M)):
    assert target not in covered
    covered[target]=a
 assert set(covered)=={a[0] for a in src[1:] if a[1]=='proof'}
 assert expected=={a[1] for a in axs[1:]},expected.symmetric_difference({a[1] for a in axs[1:]})
 tsv(r/'coverage.tsv',[['proof_module','axiom_audit_module']]+list(sorted(covered.items())))
tsv(m/'new-source.tsv',src)
tsv(r/'checks.tsv',checks)
tsv(r/'axioms.tsv',axs)
need=set()
def mark(a):
 if a in need or a=='Lean' and a not in mods:return
 need.add(a)
 for b in mods[a]['imports'].split(','):
  if b:mark(b)
for a in src[1:]:
 for b in a[-1].split(','):
  if mods.get(b)!=1:mark(b)
tsv(m/'providers.tsv',[['module','provider','source_sha256','object_sha256','imports']]+[[a,t['provider'],t['source_sha256'],t['object_sha256'],t['imports']] for a,t in mods.items() if a in need])
paths=[Path(i) for i in ['check','env','header','env-whole','check-whole']]+[p for i in ['src','logs','manifest','receipts'] for p in Path(i).glob('*')]+list(Path('.').glob('*.md'))+list(Path('.').glob('*.py'))
assert len(list(Path('src').glob('*.lean')))==len(src)-1 and len(list(Path('logs').glob('*')))==2*(len(src)-1)
assert all(x.is_file() for x in paths)
Path('SHA256SUMS').write_text(''.join(f'{sha(p)}  {p}\n' for p in sorted(paths)))
print(len(src)-1,'sources',sum(a[4] for a in src[1:]),'bytes',len(axs)-1,'theorems',len(paths),'files',sha(Path('SHA256SUMS')))
