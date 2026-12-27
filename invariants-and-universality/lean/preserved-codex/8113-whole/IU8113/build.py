from pathlib import Path
import csv, hashlib, subprocess, concurrent.futures, re, os,sys
src = Path('providers')
rows=list(csv.DictReader(Path('pin/public.tsv').open(),delimiter='\t'))
ds={}
for row in rows:
 m=row["module"]
 b=(src/(m+'.lean')).read_bytes()
 assert hashlib.sha256(b).hexdigest()==row["source_sha256"],m
 assert hashlib.sha1(b"blob %d\0"%len(b)+b).hexdigest()==row["git_blob"],m
 ds[m]=re.findall(r"^import ([A-Za-z0-9_.]+)",b.decode(),re.M)
def build(m):
 out=Path('obj')/(m+".olean")
 if out.is_file():
  return
 cmd=['lean','-t0','-j2','-DwarningAsError=true']
 if m=='IU823Scope': cmd+=['-Dlinter.unusedVariables=false']
 cmd+=['-R','providers','-o',str(out),'providers/'+m+'.lean']
 proc=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 with open('data/'+m+'.log','wb') as log:
  log.write((' '.join(cmd)+'\n').encode()+proc.stdout+('exit %d\n'%proc.returncode).encode())
 if proc.returncode:
  print(m,proc.stdout.decode()[:1500]);raise Exception(m)
 print(m,"OK",flush=True)
needed=set()
def rec(m):
 if m in ('Lean','Init') or m in needed:return
 needed.add(m)
 for d in ds[m]:rec(d)
for m in sys.argv[1:]:rec(m)
print('Needed',len(needed), 'extras',set(ds)-needed,flush=True)
with concurrent.futures.ThreadPoolExecutor(2) as pool:
 left=set(needed); done={'Lean','Init'}
 while left:
  found=[m for m in ds if m in left and set(ds[m])<=done]
  assert found,left
  list(pool.map(build,found))
  done.update(found);left.difference_update(found)
