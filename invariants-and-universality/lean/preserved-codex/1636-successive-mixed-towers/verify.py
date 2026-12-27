#!/usr/bin/env python3
"""Compile the exact delta against public sources. No modifications to the repository."""
import argparse,csv,hashlib,json,os,shutil,subprocess,tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
root=Path(__file__).resolve().parent
pin='8d34d2becf0b68072f8eb133f99b943511be3470'
lean='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
mathlib='56a005855ea17e0b0958f73ec801ae140b0a1679'
parser=argparse.ArgumentParser()
parser.add_argument('repo',type=Path,help='shalunov/math root, containing the public sources at '+pin)
parser.add_argument('--recent',type=Path,help='root for the 38 more recent public modules at 96bf4fb66e475191591f1e49dc3e75e42d60847f, defaults to repo')
parser.add_argument('--ternary',type=Path,help='root for the 20 ternary modules at 4d3418afcdedde0bde5ea40c396ef0a2caff0896, defaults to repo')
parser.add_argument('--stock-path',help='optional stock-only LEAN_PATH with pinned Mathlib already built')
parser.add_argument('--objects',action='append',type=Path,required=True,help='checked public module object tree, repeatable')
parser.add_argument('--output',type=Path,help='fresh build directory, defaults to a new temporary directory')
args=parser.parse_args()
if not __debug__:raise SystemExit('Use normal Python with assertions enabled')
def table(s):
 with (root/s).open() as f:return list(csv.DictReader(f,delimiter='\t'))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
stock=root/'stock'
def run(c,w=stock):return subprocess.check_output(c,cwd=w,text=True).strip()
assert run(['lean','--githash'])==lean and '4.35.0' in run(['lean','--version'])
assert json.load(open(stock/'lake-manifest.json'))['packages'][0]['rev']==mathlib
out=args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix='iu1636-mixed-'))
if args.output:out.mkdir(parents=True,exist_ok=False)
print('Build',out,flush=True)
objs=out/'objects';objs.mkdir()
logs=out/'receipts';logs.mkdir()
if args.stock_path:paths=args.stock_path
else:
 subprocess.run(['lake','exe','cache','get'],cwd=stock,check=True)
 paths=':'.join(str((stock/p).resolve()) for p in run(['lake','env','printenv','LEAN_PATH']).split(':'))
assert any((p:=Path(s)).name=='lean' and (p/'Mathlib').is_dir() and
           run(['git','rev-parse','HEAD'],p.parents[3])==mathlib
           for s in paths.split(':') if s)
env=dict(os.environ,LEAN_PATH=str(objs)+':'+paths)
def invoke(c,w,log):
 r=subprocess.run(c,cwd=w,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (logs/log).write_bytes(r.stdout)
 if r.returncode:raise RuntimeError((c,r.returncode,r.stdout[-3500:]))
 return r.stdout.decode()
def build(m,f,target,strict):
 flags=['--trust=0','-j1','-DwarningAsError=true']
 if strict: flags+=['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
 rel=Path(m.replace('.','/')+'.lean')
 wd=f.parents[len(rel.parts)-1]
 assert wd/rel==f,(wd,rel,f)
 cmd=['lean',*flags,'-o',str(target),str(rel)]
 output=invoke(cmd,wd,m+'.log')
 assert not any(x in output for x in ['sorryAx','warning:','error:']),m
 if m=='AuditMixed1636':
  assert 'Checked 161 declarations in 15 new modules.' in output
  assert "'IU.Model1636.Mixed.successive_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]" in output
 return cmd
def kernel(m):
 cmd=['leanchecker','-v',m]
 out=invoke(cmd,stock,m+'.kernel.log')
 assert 'replaying '+m in out.splitlines()
 return cmd
bindings=table('bindings.tsv')
sources=table('imports.tsv')
assert len(bindings)==len(sources)==660
old=[];new=[]
pins=table('revisions.tsv')
for i,(r,t,v) in enumerate(zip(sources,bindings,pins,strict=True)):
 m=r['module']
 assert v['module']==m and v['revision']==(pin if i<551 or i>=609 else '96bf4fb66e475191591f1e49dc3e75e42d60847f' if i<589 else '4d3418afcdedde0bde5ea40c396ef0a2caff0896')
 repo=(args.ternary if 589<=i<609 and args.ternary else args.recent if 551<=i<589 and args.recent else args.repo)
 f=(repo/r['path']).resolve()
 assert m==t['module'] and sha(f)==t['source_sha256']==r['sha256'],m
 assert hashlib.sha1(b'blob '+str(f.stat().st_size).encode()+b'\0'+f.read_bytes()).hexdigest()==r['git_blob']
 rel=Path(m.replace('.','/')+'.olean')
 target=objs/rel;target.parent.mkdir(exist_ok=True,parents=True)
 rec={'module':m,'source_sha256':sha(f)}
 for folder in args.objects:
  fobj=folder/rel
  if not fobj.is_file():continue
  assert sha(fobj)==t['checked_object_sha256'],m
  for ext in ('.olean','.olean.private','.olean.server','.ir','.ir.sig'):
   obj=fobj.with_suffix(ext)
   if obj.is_file():shutil.copyfile(obj,target.with_suffix(ext))
  rec['reused']=True
  break
 else:
  raise FileNotFoundError(f'No checked public object for {m}')
 rec['object_sha256']=sha(target)
 old.append(rec)
assert len(old)==660
(logs/'imports.json').write_text(json.dumps(old,indent=2)+'\n')
pool=ThreadPoolExecutor(max_workers=2)
replays={}
verify=table('sources.tsv')
assert [t['module'] for t in verify]==(root/'order.txt').read_text().split()+['AuditMixed1636']
for r in verify:
 m=r['module'];f=root/'src'/(m+'.lean');target=objs/(m+'.olean')
 assert sha(f)==r['sha256']
 cmd=build(m,f,target,True)
 k=['leanchecker','-v',m]
 replays[m]=pool.submit(kernel,m)
 new.append(dict(module=m,source_sha256=sha(f),object_sha256=sha(target),strict_command=cmd,strict_exit=0,kernel_command=k,kernel_exit=0))
 print('Strict OK',m,flush=True)
for m,future in replays.items():
 future.result()
 print('Named replay OK',m,flush=True)
pool.shutdown()
(logs/'checks.json').write_text(json.dumps(new,indent=2)+'\n')
print('PASS',len(new),'new files including audit,',len(old),'pinned inputs')
