from pathlib import Path as P
import csv,hashlib,json,os,subprocess,sys,re,shutil
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def git(p):
 data=P(p).read_bytes()
 return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def rows(p,items):
 with open(p,'w',encoding='utf-8',newline='') as f:
  w=csv.DictWriter(f,fieldnames=list(items[0]),delimiter='\t',lineterminator='\n')
  w.writeheader()
  w.writerows(items)
def run(args,log):
 with open(log,'wb') as f:rc=subprocess.run(args,stdout=f,stderr=subprocess.STDOUT).returncode
 if rc: print(log,rc,P(log).read_text()[:1200],flush=True);sys.exit(rc)
 return rc
if __name__=='__main__':
 top=sys.argv[1]
 target=P(sys.argv[2])
 target.mkdir(exist_ok=True)
 (target/'obj').mkdir(exist_ok=True)
 (target/'logs').mkdir(exist_ok=True)
 (target/'src').mkdir(exist_ok=True)
 modules=[]
 def visit(n):
  src=P(n+'.lean')
  if n in modules or not src.exists():return
  for d in re.findall(r'^import (\w+)',src.read_text(),re.M):visit(d)
  modules.append(n)
 visit(top)
 for n in modules:
  dst=target/'src'/(n+'.lean')
  if dst.exists():assert sha(n+'.lean')==sha(dst)
  else:shutil.copyfile(n+'.lean',dst)
 os.chdir(target)
 os.environ['LEAN_PATH']='obj:'+os.environ['LEAN_PATH'].rsplit(':',1)[0]
 strict='lean -j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'.split()
 data=list(csv.DictReader(P('RESULTS.tsv').open(),delimiter='\t')) if P('RESULTS.tsv').exists() else []
 assert [r['module'] for r in data]==modules[:len(data)]
 defs=[]
 for n in modules:
  p='src/'+n+'.lean'
  o='obj/'+n+'.olean'
  code=P(p).read_text()
  assert code.endswith('\n') and not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|partial)\b',code)
  a='logs/'+n+'.strict.log'
  b='logs/'+n+'.kernel.log'
  if modules.index(n)<len(data):
   row=data[modules.index(n)]
   assert sha(o)==row['object_sha256'] and sha(p)==row['source_sha256']
   defs.extend('IU4102.Native.'+x for x in re.findall(r'^theorem (\S+)',code,re.M))
   continue
  cmd=strict+['--root=src','-o',o,p]
  rc=run(cmd,a)
  kernel=['leanchecker','--verbose',n]
  kc=run(kernel,b)
  assert P(b).read_text().strip()=='replaying '+n
  assert P(a).stat().st_size==0
  ns=re.findall(r'^theorem (\S+)',code,re.M)
  defs.extend('IU4102.Native.'+x for x in ns)
  data.append(dict(module=n,source_path=p,source_bytes=P(p).stat().st_size,source_git=git(p),source_sha256=sha(p),imports=','.join(re.findall(r'^import (\w+)',code,re.M)),theorems=len(ns),object_path=o,object_sha256=sha(o),strict_command=' '.join(cmd),strict_log=a,strict_rc=rc,strict_sha256=sha(a),kernel_command=' '.join(kernel),kernel_log=b,kernel_rc=kc,kernel_sha256=sha(b)))
  print(n,len(ns),rc,kc,flush=True)
  rows('RESULTS.tsv',data)
 if len(sys.argv)>3:sys.exit(0)
 with open('Checks.lean','w',encoding='utf8') as f:
  print('import '+top,file=f)
  print('set_option autoImplicit false\nset_option relaxedAutoImplicit false',file=f)
  for d in defs:
   print('#check '+d+'\n#print axioms '+d,file=f)
  for d in ['IU4102.Native.allHeightIncidence','IU4102.Native.FixedDiagram.treeWindows','IU4102.Native.FixedDiagram.boundsFromCanonization','IU4102.Native.FixedDiagram.transferFromInfinite','IU4102.Native.commonDescent','IU4102.Native.FixedDiagram.codedObserverCuts','IU4102.Native.FixedDiagram.pairCriterion']:
   print('#check '+d+'\n#print axioms '+d,file=f)
  extras=['IU4102.Native.'+x for x in 'WithPrivatePaths PreparedSide BothExtensions ReachesThree MeetsByIndex JointBanks PairRecoding SplitTests ThreeTestObstruction RawChart'.split()]+['IU4101.Simultaneous','IU4102.statement','IU4102.bounds','IU4102.Native.CutPullback','IU4101.Presentation','IU4103.PrefixGeometry','IU4101.Attained','IU4102.ZF','IU4102.AD']
  for n in modules:extras.extend('IU4102.Native.'+x for x in re.findall(r'^(?:def|structure) (\S+)',P('src/'+n+'.lean').read_text(),re.M))
  for d in extras:
   print('#print '+d,file=f)
 c=strict+['Checks.lean']
 ac=run(c,'logs/import.log')
 log=P('logs/import.log').read_text()
 assert all(("'" + n + "' depends on axioms:" in log or "'"+n+"' does not depend on any axioms" in log) for n in defs)
 assert 'sorryAx' not in log
 for m in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log):
  assert set(x.strip() for x in m.split(',')) <= {'Classical.choice','Quot.sound','propext'},m
 assert len(defs)==len(set(defs))
 ver=subprocess.check_output(['lean','--version'],text=True).strip()
 assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in ver
 info=dict(version=ver,mathlib_pin='56a005855ea17e0b0958f73ec801ae140b0a1679',mathlib_imported=False,modules=len(data),theorems=len(defs),command=' '.join(c),rc=ac,input_sha256=sha('Checks.lean'),log_sha256=sha('logs/import.log'),strict_lean_sha256=sha(shutil.which('lean')),leanchecker_sha256=sha(shutil.which('leanchecker')))
 P('CHECKS.json').write_text(json.dumps(info,indent=2)+'\n')
 print(info)

