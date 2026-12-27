"""Verify the new sources with pinned prior objects and stock Lean 4.35.0."""
import hashlib,json,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
dest=Path(sys.argv[1]).resolve()
objdirs=[Path(x).resolve() for x in sys.argv[2:]]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def dump(p,content):p.write_text(json.dumps(content,ensure_ascii=False,indent=2)+'\n')
m=json.loads((root/'manifest.json').read_text())
assert sha(root/'verify.py')==m['checker_sha256']
assert sha(root/'provenance/manifest.json')==m['original_manifest_sha256']
assert sha(root/'provenance/source-pins.tsv')==m['public_pins_sha256']
flags='--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'.split()
dest.mkdir()
names=[n for r in m['delta'] for n in r['theorems']]
assert len(names)==len(set(names))==m['new_count']
assert [(r['module'],n) for r in m['delta'] for n in r['theorems']]==[tuple(l.split('\t')) for l in (root/'names.tsv').read_text().splitlines()]
seq=m['dependencies']+m['delta']
seen={'Lean'}
for r in seq:
 src=root/r['source']
 assert sha(src)==r['source_sha256']
 assert hashlib.sha1(('blob '+str(src.stat().st_size)+chr(0)).encode()+src.read_bytes()).hexdigest()==r['git_blob']
 imports=re.findall(r'^import (\S+)',src.read_text(),re.M)
 assert imports==r['imports'] and set(imports)<=seen and r['module'] not in seen
 seen.add(r['module'])
assert sha(root/'source-order.tsv')==m['order_sha256']
assert sha(root/'provenance/public.ndjson')==m['public_receipts_sha256']
runs=[]
tools={n:sha(Path(shutil.which(n))) for n in ('lean','leanchecker')}
def run(*cmd,stdin=None):
 p=subprocess.run(cmd,input=stdin,text=True,capture_output=True)
 log=dict(command=cmd,exit=p.returncode,stdout=p.stdout,stderr=p.stderr)
 if stdin is not None:log['stdin']=stdin
 runs.append(log)
 print('exit',p.returncode,*cmd,flush=True)
 if p.returncode or p.stderr:
  dump(dest/'failed.json',log)
  raise ValueError((p.stdout+p.stderr)[:1600])
 return p.stdout
with tempfile.TemporaryDirectory(dir=dest) as td:
 wd=Path(td)
 os.chdir(wd)
 os.environ.update(LEAN_PATH=td,LEAN_NUM_THREADS='1',LC_ALL='C.UTF-8')
 ver=run('lean','--version')
 assert 'version 4.35.0,' in ver and m['toolchain'] in ver
 assert run('git','-C',os.environ['MATHLIB_DIR'],'rev-parse','HEAD').strip()==m['mathlib']
 for r in m['dependencies']:
  assert sha(root/r['source'])==r['source_sha256']
  fn=r['module']+'.olean'
  if not objdirs:
   src=root/r['source']
   shutil.copyfile(src,wd/src.name)
   run('lean',*flags,'-o',fn,src.name)
   assert sha(wd/fn)==r['object_sha256'],fn
   continue
  src=next(d/fn for d in objdirs if (d/fn).is_file() and sha(d/fn)==r['object_sha256'])
  shutil.copyfile(src,wd/fn)
 assert len(list(wd.glob('*.olean')))==len(m['dependencies'])
 out={}
 objects={}
 for r in m['delta']:
  n=r['module']
  src=root/r['source']
  assert sha(src)==r['source_sha256']
  shutil.copyfile(src,wd/src.name)
  assert sha(wd/src.name)==r['source_sha256']
  assert not (wd/(n+'.olean')).exists()
  out[n]=run('lean',*flags,'-o',n+'.olean',src.name)
  objects[n]=sha(wd/(n+'.olean'))
  if n in m['proof_modules']: assert not out[n].strip()
 for n in m['proof_modules']:
  raw=run('leanchecker','--verbose',n)
  assert raw.strip()=='replaying '+n
 for n,path in [('TelescopeQO622','fresh-import'),('AxiomsQO622','axioms'),('KernelQO622','named-kernel')]:
  check=run('lean',*flags,'--stdin',stdin=(wd/(n+'.lean')).read_text())
  assert check==out[n],n
  (dest/(path+'.txt')).write_text(check)
 for n in names:
  assert re.search(r'^@?'+re.escape(n)+r'(?:\.\{| :)',out['TelescopeQO622'],re.M),n
 assert out['KernelQO622'].splitlines()==['PASS '+n for n in names]
 ax=re.findall(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])",out['AxiomsQO622'],re.M)
 assert [n for n,_ in ax]==names
 checked={}
 for n,entry in ax:
  v=re.sub(r'\.\{[^}]*\}','',entry)
  vals=v.split('[')[-1][:-1].split(', ') if '[' in v else []
  assert set(vals)<={'Classical.choice','propext','Quot.sound'}
  checked[n]=vals
 for r in m['dependencies']:assert sha(wd/(r['module']+'.olean'))==r['object_sha256']
 for n,v in objects.items():assert sha(wd/(n+'.olean'))==v
 record=dict(manifest_sha256=sha(root/'manifest.json'),tools=tools,
  environment=dict(LEAN_PATH='isolated directory containing only pinned dependency objects and these new modules',LEAN_NUM_THREADS='1',LC_ALL='C.UTF-8'),
  runs=runs,objects=objects,axioms=checked)
 dump(dest/'original.json',record)
 print('Verified',len(m['proof_modules']),'new modules and',len(checked),'named proofs.')
