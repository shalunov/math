from pathlib import Path
import re,hashlib,csv
sha=lambda x: hashlib.sha256(x.read_bytes()).hexdigest()
def blob(x):
 data=x.read_bytes()
 return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()
def tsv(p,rows):
 p.write_text(''.join('\t'.join(map(str,z))+'\n' for z in rows))
old=Path('@ORIGINAL_WORKSPACE_ROOT@/Positive1796')
m=Path('manifest')
r=Path('receipts')
mods={}
for name in ('providers','new-source'):
 for a in csv.DictReader((old/'manifest'/(name+'.tsv')).open(),delimiter='\t'):
  if a.get('kind')=='audit':continue
  assert sha(old/a['local_object'])==a['object_sha256']
  mods[a['module']]=[a['module'],a.get('replay_commit','Positive1796'),a['path'],a['git_blob'],a['source_sha256'],a['object_sha256'],a['direct_imports']]
tsv(m/'providers.tsv',[['module','revision','path','git_blob','sha256','olean_sha256','imports'],*mods.values()])
tsv(m/'external.tsv',[['external_path','sha256']]+[[x,sha(x)] for x in [old/'SHA256SUMS',old/'env',*sorted((old/'manifest').glob('*.tsv'))]])
for row in csv.DictReader(open('upstream/closure.tsv'),delimiter='\t'):
 a=row['module']
 if a in mods:assert mods[a][4:6]==[row['sha256'],row['object_sha256']]
 else:
  assert sha(Path('upstream/objects',a+'.olean'))==row['object_sha256']
  mods[a]=1
for row in csv.DictReader(open('gch/closure.tsv'),delimiter='\t'):
 a=row['module']
 if a in mods:assert mods[a][4:6]==[row['sha256'],row['object_sha256']]
 else:
  assert sha(Path('gch/objects',a+'.olean'))==row['object_sha256']==row['public_object_sha256']
  mods[a]=1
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
 assert not re.search(r'\b(sorry|admit|unsafe|partial|noncomputable)\b',t)
 deps=re.findall(r'^import (\w+)',t,re.M)
 assert all(i in mods or i=='Lean' for i in deps)
 mods[a]=1
 src.append([a,'audit' if a.startswith('Audit') else 'proof',p,blob(p),p.stat().st_size,len(t.splitlines()),sha(p),o,o.stat().st_size,sha(o),','.join(deps)])
 checks.append([a,sha(p),sha(o),l,l.stat().st_size,sha(l),0,k,k.stat().st_size,sha(k),0])
 if a.startswith('Audit'):
  assert 'Axiom audit passed' in l.read_text()
  for b,c in re.findall(r"^'([^']+)' (.+)$",l.read_text(),re.M):axs.append([a,b,c])
tsv(m/'new-source.tsv',src)
tsv(r/'checks.tsv',checks)
tsv(r/'axioms.tsv',axs)
paths=[Path(i) for i in ['check','env','top-env','checkTop','upstream/resolve.py','upstream/closure.tsv','checkGCH','gch-env','gch/closure.tsv','gch/source-order.tsv','gch/mathdep.py','gch/build.py','gch/plan.py']]+[p for i in ['src','logs','manifest','receipts','upstream/logs','gch/logs'] for p in Path(i).glob('*')]+list(Path('.').glob('*.md'))+list(Path('.').glob('*.py'))
assert len(list(Path('src').glob('*.lean')))==len(src)-1 and len(list(Path('logs').glob('*')))==2*(len(src)-1)
assert all(x.is_file() for x in paths)
Path('SHA256SUMS').write_text(''.join(f'{sha(p)}  {p}\n' for p in sorted(paths)))
print(len(src)-1,'sources',sum(a[4] for a in src[1:]),'bytes',len(axs)-1,'theorems',len(paths),'files',sha(Path('SHA256SUMS')))
