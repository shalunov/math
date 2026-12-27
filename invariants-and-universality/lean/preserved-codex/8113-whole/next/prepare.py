import csv,subprocess,hashlib
from pathlib import Path
def rows(f):
 return list(csv.DictReader(Path(f).open(),delimiter='\t'))
def digest(p):
 return hashlib.sha256(p.read_bytes()).hexdigest()
frozen={r['module']:r for r in rows('../receipts/objects.tsv')}
def git(p):
 b=p.read_bytes()
 return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
pin=Path('pin/PORTABLE-SOURCE-ORDER.tsv')
assert git(pin)=='aa617e9a31dea42956286ec874d3a2813275f905'
assert digest(Path('../obj/IU8113Images.olean'))=='11272736fa5be7314bf370a70980fedc02601df6112bfbe6dd7978a14eb654a2'
assert digest(Path('../src/IU8113Images.lean'))=='162c1ab303766d1a5da2deb19723bdb01f845d4606b77055df28ad693cd0b6ae'
allrows=rows(pin)
with open('pin/loading.tsv','w') as f:
 print('module','git_blob','sha256','olean_sha256','source',sep='\t',file=f)
 for row in allrows:
  m=row['module']
  prefix=Path('..' if m in frozen else '.')
  src=prefix/'providers'/(m+'.lean')
  obj=prefix/'obj'/(m+'.olean')
  assert git(src)==row['git_blob'] and digest(src)==row['source_sha256'], m
  if m in frozen:
   assert digest(obj)==frozen[m]['olean_sha256']
  elif not obj.is_file():
   cmd=['lean','-t0','-j2','-DwarningAsError=true','-R','providers','-o',str(obj),str(src)]
   result=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
   (Path('logs')/(m+'.log')).write_bytes((' '.join(cmd)+'\n').encode()+result.stdout+('exit %d\n'%result.returncode).encode())
   if result.returncode:print(result.stdout.decode()[:800]);raise RuntimeError(m)
   print(m, flush=True)
  print(m,row['git_blob'],digest(src),digest(obj),prefix,sep='\t',file=f,flush=True)
  if m=='IU8111Families':break
