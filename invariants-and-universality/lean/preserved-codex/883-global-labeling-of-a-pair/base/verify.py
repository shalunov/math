"""Reproduce only the six new modules' strict, named kernel and axiom checks.
Public dependencies are unpacked source inputs. No archived project binary is used.
"""
import os, re, sys, subprocess as sp, hashlib, pathlib, shlex
P=pathlib.Path
dest=P('receipts' if '--record' in sys.argv else 'replay')
dest.mkdir(exist_ok=False)
P('o').mkdir(exist_ok=True)
P('objects').mkdir(exist_ok=True)
os.environ['LEAN_PATH']=os.pathsep.join([str(P('o').resolve()),str(P('objects').resolve())])
def sha(d):return hashlib.sha256(d).hexdigest()
def blob(d):return hashlib.sha1(b'blob %d\0'%len(d)+d).hexdigest()
def run(args, log):
 with (dest/log).open('a') as out:
  print('$ '+shlex.join(args),file=out,flush=True)
  code=sp.run(args,stdout=out,stderr=sp.STDOUT).returncode
  print('exit',code,file=out,flush=True)
  if code:sys.exit(code)
run(['lean','--version'],'toolchain.log')
if 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' not in (dest/'toolchain.log').read_text():sys.exit('compiler mismatch')
mods=P('modules.txt').read_text().splitlines()
seen={'Init','Lean'}
with (dest/'bindings.tsv').open('w') as out:
 print('module\tfile\tbytes\tgit_blob\tsha256\tolean_sha256\tdirect_imports',file=out)
 def bind(m,p,obj):
  data=p.read_bytes()
  deps=re.findall(r'^import (\w+)',data.decode(),re.M)
  assert set(deps)<=seen,(m,set(deps)-seen)
  seen.add(m)
  print(m,p,len(data),blob(data),sha(data),sha(obj.read_bytes()),','.join(deps),sep='\t',file=out,flush=True)
 for line in P('imports/required.tsv').read_text().splitlines():
  m,path,b,h=line.split('\t')
  f=P('public/'+m+'.lean'); data=f.read_bytes()
  assert sha(data)==h and blob(data)==b,m
  obj=P('o/'+m+'.olean')
  if '--record' not in sys.argv:
   run(['lean','-j2','-o',str(obj),str(f)],'public-imports.log')
  bind(m,f,obj)
 for m in mods:
  f=P('new/'+m+'.lean');obj=P('objects/'+m+'.olean')
  print('strict',m,flush=True)
  run(['lean','-j2','-t0','-DwarningAsError=true','-R','new','-o',str(obj),str(f)],'strict.log')
  bind(m,f,obj)
for m in mods:
 print('kernel',m,flush=True)
 run(['leanchecker','-v',m],'kernel.log')
run(['lean','-j2','-t0','-DwarningAsError=true','Head.lean'],'head.log')
run(['lean','-j2','-t0','-DwarningAsError=true','Axioms.lean'],'axioms.log')
data=(dest/'axioms.log').read_text()
targets=re.findall(r'^#print axioms (\S+)',P('Axioms.lean').read_text(),re.M)
assert targets and len(set(targets))==len(targets)
for t in targets:
 m=re.search("'"+re.escape(t)+"' depends on axioms: \\[(.*?)\\]",data,re.S)
 if not m:
  assert "'"+t+"' does not depend on any axioms" in data,t
 else:
  assert set(a.strip() for a in m.group(1).split(','))<={'propext','Classical.choice','Quot.sound'},m.group()
print(len(targets),'theorems, standard axioms only',flush=True)
