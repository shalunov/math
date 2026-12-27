from pathlib import Path as P
import csv, os, hashlib, subprocess, json, re
base=P(__file__).resolve().parent
repo=base.parent/'donor/public.git'
pin='bb216c1b4a63260d65a8b60a0973bf8cefb3ffa4'
def git(*a):return subprocess.check_output(['git','-C',repo,*a])
ls=git('ls-tree','-r',pin,'invariants-and-universality/lean').decode().splitlines()
paths={i.split('\t')[1]:i.split()[2] for i in ls if i.endswith('.lean')}
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
table={r[0]:r for r in csv.reader(open(base/'providers-in-order.tsv'),delimiter='\t') if r[-1]=='1'}
order={}
external=set()
def visit(m):
 if m in order:return
 if m not in table:
  external.add(m);return
 _,rel,s,o,_=table[m]
 f=base/'src'/(m+'.lean')
 for name,b in paths.items():
  if name.endswith('/'+m+'.lean'):
   raw=git('cat-file','blob',b)
   if hashlib.sha256(raw).hexdigest()==s:break
 else:raise ValueError((m,rel))
 if m!='CohenModel':
  if not f.exists():f.write_bytes(raw)
  assert sha(f)==s
 imports=re.findall(r'^(?:public )?import ([\w.]+)',raw.decode(),re.M)
 for d in imports:visit(d)
 order[m]=dict(module=m,path=name,source_git_blob=b,source_sha256=s,object_sha256=o,imports=imports)
visit('IU11121Model')
if __name__=='__main__':
 print('pinned',len(order),'outside',len(external))
 print(list(order)[:14])
 for m in sorted(external):print(m,any((P(l)/(m.replace('.','/')+'.olean')).is_file() for l in os.environ['LEAN_PATH'].split(':')))
 (base/'ordered.json').write_text(json.dumps(order,indent=2)+'\n')
