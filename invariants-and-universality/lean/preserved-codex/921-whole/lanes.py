import csv, shutil, hashlib, subprocess, os, time, sys
from pathlib import Path
def read(tab):
 return {r['module']:r for r in csv.DictReader(open('receipts/'+tab+'.tsv'),delimiter='\t')}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
wide=read('original911')
joint=read('joint')
small=read('original921')
small['IU211Capture']=joint['IU211Capture']
cat='IUBorelCategoryStock'
affected={cat}
for k,r in wide.items():
 if set(r['direct_imports'].split(','))&affected:affected.add(k)
assert len(affected)==26
libs=Path('lib911')
logs=Path('receipts/911')
sources=Path('sources911')
for d in [libs,logs,sources,Path('combined'),Path('lib921')]:d.mkdir(exist_ok=True)
def link(src,dst):
 if not dst.exists():dst.symlink_to(os.path.relpath(src,dst.parent))
 assert dst.resolve()==src.resolve()
 if src.suffix=='.olean':
  for ext in ['.olean.server','.olean.private','.ir','.ir.sig','.ir.server','.ir.private']:
   side=src.with_suffix(ext)
   if side.exists():link(side,dst.with_suffix(ext))
def verified(o,f):
 assert o.is_file() and f.is_file() and sha(o)==f.read_text().strip(),o
for k,r in wide.items():
 p=Path('base',r['published_path'])
 assert r['sha256']==sha(p)
 o=libs/(k+'.olean')
 if k not in affected:
  b=Path('lib')/o.name
  verified(b,Path('receipts/providers',k+'.sha'))
  link(b,o)
  continue
 q=sources/(k+'.lean')
 if not q.exists():shutil.copyfile(p,q)
 assert sha(q)==r['sha256']
 if (logs/(k+'.sha')).exists():
  verified(o,logs/(k+'.sha'))
  continue
 c=['lean','--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true','--root=sources911','-o',str(o),str(q)]
 (logs/(k+'.cmd')).write_text(' '.join(c)+'\n')
 t=time.time()
 with open(logs/(k+'.log'),'w') as fd:
  rc=subprocess.run(c,stdout=fd,stderr=subprocess.STDOUT,env=os.environ|{'LEAN_PATH':str(libs.resolve())+':'+Path('receipts/stock-path').read_text().strip()}).returncode
 (logs/(k+'.exit')).write_text(str(rc)+'\n')
 print(k,rc,round(time.time()-t,1),flush=True)
 if rc:print((logs/(k+'.log')).read_text()[:1500]);sys.exit(1)
 (logs/(k+'.sha')).write_text(sha(o)+'\n')
for k in small:
 b=Path('lib',k+'.olean')
 verified(b,Path('receipts/providers',k+'.sha'))
 link(b,Path('lib921',b.name))
with open('receipts/resolution.tsv','w') as f:
 print('module','built_in','source_blob','object_sha256','direct_imports',sep='\t',file=f)
 for k,r in joint.items():
  folder=libs if k in wide and k!=cat else Path('lib921')
  b=folder/(k+'.olean')
  link(b,Path('combined',b.name))
  print(k,'original911' if k in affected-{cat} else 'common' if k in wide and k!=cat else 'original921',r['git_blob'],sha(b),r['direct_imports'],sep='\t',file=f)
assert sha(Path('combined',cat+'.olean'))==sha(Path('lib921',cat+'.olean'))
print('Complete separate root directories and combined selection')
