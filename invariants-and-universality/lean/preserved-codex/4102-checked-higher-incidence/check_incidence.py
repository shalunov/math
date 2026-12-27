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
 target.mkdir()
 (target/'obj').mkdir()
 (target/'logs').mkdir()
 (target/'src').mkdir()
 modules=[]
 def visit(n):
  src=P(n+'.lean')
  if n in modules or not src.exists():return
  for d in re.findall(r'^import (\w+)',src.read_text(),re.M):visit(d)
  modules.append(n)
 visit(top)
 for n in modules:
  shutil.copyfile(n+'.lean',target/'src'/(n+'.lean'))
 os.chdir(target)
 os.environ['LEAN_PATH']='obj:'+os.environ['LEAN_PATH'].split(':',1)[1]
 strict='lean -j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'.split()
 data=[]
 defs=[]
 for n in modules:
  p='src/'+n+'.lean'
  o='obj/'+n+'.olean'
  code=P(p).read_text()
  assert code.endswith('\n') and not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|partial)\b',code)
  a='logs/'+n+'.strict.log'
  b='logs/'+n+'.kernel.log'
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
 with open('Checks.lean','w',encoding='utf8') as f:
  print('import '+top,file=f)
  print('set_option autoImplicit false\nset_option relaxedAutoImplicit false',file=f)
  for d in defs:
   print('#check '+d+'\n#print axioms '+d,file=f)
  for d in ['IU4102.Native.allHeightDisagreement','IU4102.Native.FixedDiagram.treeWindows','IU4102.Native.FixedDiagram.boundsFromCanonization','IU4102.Native.FixedDiagram.transferFromInfinite','IU4102.Native.commonDescent','IU4102.Native.FixedDiagram.codedObserverCuts','IU4102.Native.FixedDiagram.pairCriterion']:
   print('#check '+d+'\n#print axioms '+d,file=f)
  for d in ["IU4102.Native.AllIncidences","IU4102.Native.RichSide","IU4102.Native.BothExtensions","IU4102.Native.Representatives","IU4102.Native.CopiedLink","IU4102.Native.copiedLinkF","IU4102.Native.CopiesAt","IU4102.Native.PreparedSide","IU4102.Native.ForwardBound","IU4102.Native.forwardBoundF","IU4102.Native.RichIncident","IU4102.Native.ReadsDown","IU4102.Native.ReadsUp","IU4102.Native.SlotBound","IU4102.Native.slotBoundF","IU4102.Native.IncidentSlot","IU4102.Native.incidentSlotF","IU4102.Native.IncidentBound","IU4102.Native.incidentBoundF","IU4102.Native.ToWrite","IU4102.Native.toWriteF","IU4102.Native.Written","IU4102.Native.writtenF","IU4102.Native.InstallDigit","IU4102.Native.installDigitF","IU4102.Native.RosterExtension","IU4102.Native.IncompatibleSections","IU4102.Native.IncidentSections","IU4102.Native.LiveRequest","IU4102.Native.liveRequestF","IU4102.Native.MeetsRequest","IU4102.Native.meetsRequestF","IU4102.Native.IncidentTest","IU4102.Native.incidentTestF","IU4102.Native.IncidentSet","IU4102.Native.incidentSetF","IU4102.Native.MiddleExtension","IU4102.Native.ObserverIncidence","IU4102.Native.PairAxes","IU4102.Native.PairedSection","IU4102.Native.FibreTrials","IU4102.Native.GridTrials","IU4102.Native.PayloadRequest","IU4102.Native.PartTrials","IU4102.Native.ToEndpoint","IU4102.Native.toEndpointF","IU4102.Native.PullIncident","IU4102.Native.pullIncidentF","IU4102.Native.ReachesOnSections","IU4102.Native.SingletonWing","IU4102.Native.Available","IU4102.Native.availableF","IU4102.Native.RequestCode","IU4102.Native.requestCodeF","IU4102.Native.OffRank","IU4102.Native.CoversBackground","IU4102.Native.WithPrivatePaths","IU4102.Native.ObserverDisagreement","IU4102.Native.SplitTests","IU4102.Native.ThreeTestObstruction","IU4102.Native.ReachesThree","IU4102.Native.MeetsByIndex","IU4102.Native.JointSplit","IU4102.Native.TypedPair","IU4102.Native.ThreeCharts","IU4102.Native.SplitChart","IU4102.Native.MiddleRealization","IU4102.Native.CrossProjections","IU4102.Native.PairSide","IU4102.Native.PairRecoding","IU4102.Native.StrictAt","IU4102.Native.ForkAt","IU4102.Native.RawChart","IU4101.Simultaneous","IU4102.statement","IU4102.bounds","IU4102.Native.CutPullback","IU4101.Presentation","IU4103.PrefixGeometry","IU4101.Attained","IU4102.ZF","IU4102.AD"]:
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

