"""Verify the new delta only using the original compiled imports.
Use Python 3.10+ from this directory with stock Lean 4.35.0 on PATH.
The first argument is the existing frozen base workspace.
"""
import hashlib, os, re, shlex, subprocess, sys
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
root=Path(sys.argv[1]).resolve()
record='--record' in sys.argv[2:]
dest=Path('receipts' if record else 'replay')
assert Path('pins/frozen-bindings.tsv').read_bytes()==(root/'receipts/bindings.tsv').read_bytes()
assert Path('pins/public.tsv').read_bytes()==(root/'imports/required.tsv').read_bytes()
assert Path('pins/revision').read_bytes()==(root/'imports/revision').read_bytes()
seen={'Init','Lean'}
base={}
for row in Path('pins/frozen-bindings.tsv').read_text().splitlines()[1:]:
 m,f,n,b,h,o,imports=row.split('\t')
 s=(root/f).read_bytes()
 assert (str(len(s)),blob(s),sha(s))==(n,b,h),m
 obj=root/('o' if f.startswith('public/') else 'objects')/(m+'.olean')
 assert sha(obj.read_bytes())==o,(m,'object mismatch')
 seen.add(m)
 base[m]=o
assert len(base)==66
dest.mkdir(exist_ok=False)
out=Path('checked' if record else 'replay-objects')
out.mkdir(exist_ok=False)
os.environ['LEAN_PATH']=os.pathsep.join(str(x) for x in (root/'o',root/'objects',out.resolve()))
def run(log,cmd):
 with (dest/(log+'.log')).open('a') as f:
  print('$ '+shlex.join(cmd),file=f,flush=True)
  status=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT).returncode
  print('exit',status,file=f)
 if status: sys.exit(status)
run('toolchain',['lean','--version'])
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in (dest/'toolchain.log').read_text()
with (dest/'inputs.log').open('w') as r:
 print('base source and object checks passed',len(base),file=r)
 print('base bindings sha256',sha(Path('pins/frozen-bindings.tsv').read_bytes()),file=r)
 print('IU883Obstruction.olean sha256',base['IU883Obstruction'],file=r)
mods=Path('modules.txt').read_text().splitlines()
theorems=[]
flags=['lean','-j2','-t0','-DwarningAsError=true']
with (dest/'bindings.tsv').open('w') as f:
 print('module\tfile\tbytes\tgit_blob\tsha256\tolean_sha256\tdirect_imports',file=f)
 for m in mods:
  p=Path('src')/(m+'.lean')
  s=p.read_bytes()
  imports=re.findall(r'^import (\w+)$',s.decode(),re.M)
  assert set(imports)<=seen and len(imports)==1
  theorems.extend('IU883.Causal.'+t for t in re.findall(r'^theorem (\w+)\b',s.decode(),re.M))
  o=out/(m+'.olean')
  print('strict',m,flush=True)
  run('strict',flags+['-R','src','-o',str(o),str(p)])
  print(m,p,len(s),blob(s),sha(s),sha(o.read_bytes()),','.join(imports),sep='\t',file=f,flush=True)
  seen.add(m)
for m in mods:
 print('kernel',m,flush=True)
 run('kernel',['leanchecker','-v',m])
assert all(('replaying '+m+'\nexit 0') in (dest/'kernel.log').read_text() for m in mods)
run('head',flags+['Head.lean'])
run('axioms',flags+['Axioms.lean'])
assert theorems==re.findall(r'^#print axioms (\S+)',Path('Axioms.lean').read_text(),re.M)
assert len(set(theorems))==len(theorems)
a=(dest/'axioms.log').read_text()
for name in theorems:
 m=re.search("'"+re.escape(name)+"' depends on axioms: \\[(.*?)\\]",a,re.S)
 if not m:
  assert "'"+name+"' does not depend on any axioms" in a,name
 else:
  assert set(x.strip() for x in m.group(1).split(','))<={'propext','Classical.choice','Quot.sound'},name
print(len(theorems),'theorems with standard axioms only')
