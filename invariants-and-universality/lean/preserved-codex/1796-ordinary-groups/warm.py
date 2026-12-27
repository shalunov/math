import csv,os,hashlib,subprocess,sys,re
from pathlib import Path as P
def tab(p):return {r['module']:r for r in csv.DictReader(open(p),delimiter='\t')}
def sh(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def cmd(*a):return subprocess.check_output(a,text=True).strip()
prev=P('../Embedding1796/Shkarin1796-Embedding')
warm=tab(prev/'manifest/replay-order.tsv')
ext=tab(prev/'manifest/external.tsv')
assert cmd('lean','--githash')=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
assert cmd('git','-C','../mathlib','rev-parse','HEAD')=='56a005855ea17e0b0958f73ec801ae140b0a1679'
def obj(m):
 found=[P(d)/(m.replace('.','/')+'.olean') for d in os.environ['LEAN_PATH'].split(':') if (P(d)/(m.replace('.','/')+'.olean')).is_file()]
 assert len(found)==1,(m,found)
 return found[0]
for m,r in warm.items():
 if r['origin']=='audit':continue
 p=prev/r['path']
 assert sh(p)==r['source_sha256'] and cmd('git','hash-object',p)==r['git_blob'] and sh(obj(m))==r['object_sha256'],m
 if r['origin']=='embedding':assert sh(P('../Embedding1796')/r['provider_path'])==sh(p)
print('warm graph intact',len(warm)-1)
