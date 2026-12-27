"""Record only new proof work in a fresh directory. Never replay a parent."""
from pathlib import Path as P
import csv, hashlib, os, re, subprocess, shutil, sys
assert __debug__
out=P(sys.argv[1])
out.mkdir()
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def git(p):
 b=P(p).read_bytes()
 return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
def rows(p):
 with open(p) as f:return list(csv.DictReader(f,delimiter='\t'))
def tsv(p,o):
 with p.open('w') as f:
  for row in o:print(*row,file=f,sep='\t')
def run(cmd,f):
 print('$',' '.join(cmd),file=f,flush=True)
 r=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
 print('exit',r.returncode,file=f,flush=True)
 if r.returncode:raise RuntimeError(' '.join(cmd))
def parents():
 subprocess.run(['sha256sum','--check','--quiet','SHA256SUMS'],cwd='..',check=True)
 assert git('pin/PORTABLE-SOURCE-ORDER.tsv')=='aa617e9a31dea42956286ec874d3a2813275f905'
 assert git('pin/821receipt.tsv')=='d5c8ae7d5474bca312abec403dcd2e3ace570fe9'
 assert sha('../src/IU8113Images.lean')=='162c1ab303766d1a5da2deb19723bdb01f845d4606b77055df28ad693cd0b6ae'
 assert sha('../obj/IU8113Images.olean')=='11272736fa5be7314bf370a70980fedc02601df6112bfbe6dd7978a14eb654a2'
 tab=[('module','revision','path','git_blob','source_sha256','olean_sha256','origin')]
 done=set()
 public='4a3920449e2f988044fcf66924b2bfef306c85f7'
 def add(m,r,p,b,s,f,orig):
  path=P(f); obj=path.parent.parent/'obj'/(m+'.olean')
  assert git(path)==b and sha(path)==s, m
  assert m not in done,m
  done.add(m)
  tab.append((m,r,p,b,s,sha(obj),orig))
 old={r['module']:r for r in rows('../receipts/objects.tsv')}
 for row in rows('../pin/public.tsv'):
  m=row['module']
  add(m,P('../pin/revision').read_text().strip(),row['repo_path'],row['git_blob'],
      row['source_sha256'],'../providers/'+m+'.lean','frozen public')
  assert tab[-1][-2]==old[m]['olean_sha256']
 add('IU8113Images','01a2b494-a0a6-7343-86f1-31439f7bc990','src/IU8113Images.lean',
     git('../src/IU8113Images.lean'),sha('../src/IU8113Images.lean'),'../src/IU8113Images.lean','frozen original')
 common=0
 for a in rows('pin/PORTABLE-SOURCE-ORDER.tsv'):
  m=a['module']
  if m in old:
   assert git('../providers/'+m+'.lean')==a['git_blob'] and old[m]['source_sha256']==a['source_sha256']
   common+=1
  else:
   rev=a['public_commit_or_same_release']
   add(m,public if rev=='same release' else rev,a['source_path'],a['git_blob'],a['source_sha256'],
       'providers/'+m+'.lean','8111 public')
  if m=='IU8111Families':break
 assert common==23 and len(done)==109
 active=False
 for a in rows('pin/821receipt.tsv'):
  m=a['module']
  if m=='J821Thin':active=True
  if not active:continue
  add(m,public,'invariants-and-universality/lean/preserved-codex/821/src/'+m+'.lean',
      a['git_blob'],a['source_sha256'],'providers/'+m+'.lean','821 public')
  if m=='J821Residual':break
 assert len(done)==115
 return tab
assert os.environ['LEAN_PATH']==str(P.cwd())+'/obj:'+str(P.cwd())+'/../obj'
assert '56a005855ea17e0b0958f73ec801ae140b0a1679' in P('../pin/lake-manifest.json').read_text()
version=subprocess.check_output(['lean','--version']).decode().strip()
assert '4.35.0' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
tab=parents()
deps=out/'dependencies.tsv'
tsv(deps,tab)
mods=['IU8113'+s for s in 'Moving Packed Positive Prefix Regular Tail Tests Density Pull Union Lookup Rate Pieces Whole'.split()]
cmd=['lean','-t0','-j2','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-R','src']
def headers(f):
 print(version,file=f)
 for p in [shutil.which('lean'),'../pin/lake-manifest.json','../pin/lean-toolchain','../SHA256SUMS',
           'verify.py','setup','pin/PORTABLE-SOURCE-ORDER.tsv','pin/821receipt.tsv',deps]:
  print(sha(p),p,file=f)
 print('LEAN_PATH='+os.environ['LEAN_PATH'],file=f)
 print('frozen manifest verified, 23 common sources identical, 115 input modules',file=f)
new=out/'new.tsv'
strict=out/'strict.log'
entries=[('module','imports','git_blob','source_sha256','olean_sha256','named_roots')]
names=[]
with strict.open('w') as f:
 headers(f)
 for m in mods:
  src=P('src')/(m+'.lean')
  obj=P('obj')/(m+'.olean')
  txt=src.read_text()
  named=re.findall(r'^(?:def|theorem) ([\w.]+)',txt,re.M)
  names.extend(['IU8113.'+n for n in named])
  depset=re.findall(r'^import (\w+)',txt,re.M)
  digest=sha(src)
  print(digest,src,file=f)
  run(cmd+['-o',str(obj),str(src)],f)
  assert sha(src)==digest
  print(sha(obj),obj,file=f)
  entries.append((m,','.join(depset),git(src),digest,sha(obj),len(named)))
 tsv(new,entries)
 print(sha(new),new,file=f)
 print('PASS',len(mods),'modules',len(names),'named declarations',file=f)
assert len(names)==len(set(names))
def check():
 assert tab==parents()
 for m,_,_,s,o,_ in entries[1:]:
  assert sha('src/'+m+'.lean')==s and sha('obj/'+m+'.olean')==o
for scope,probe,extra in [('kernel','src/KernelWhole.lean',['--run']),('axioms','src/AuditWhole.lean',[])]:
 check()
 log=out/(scope+'.log')
 with log.open('w') as f:
  headers(f)
  for p in [strict,new,probe]:print(sha(p),p,file=f)
  run(cmd+extra+[probe],f)
 text=log.read_text()
 if scope=='kernel':
  assert re.findall(r'^matched (\S+)$',text,re.M)==names
 else:
  allowed={'Classical.choice','Quot.sound','propext'}
  actual=set()
  for name in names:
   a=re.search("^'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",text,re.M)
   assert a,name
   if a[1]:actual.update(a[1].split(', '))
  assert actual<=allowed,actual
  with log.open('a') as f:print('PASS',len(names),'named declarations, union',sorted(actual),file=f)
 print(scope,sha(log),flush=True)
check()
print('PASS',len(mods),'modules',len(names),'named declarations')
