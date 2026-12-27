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
  for d in ['IU4102.Native.allHeightComparisons','IU4102.Native.FixedDiagram.treeWindows','IU4102.Native.FixedDiagram.boundsFromCanonization','IU4102.Native.FixedDiagram.transferFromInfinite','IU4102.Native.commonDescent','IU4102.Native.FixedDiagram.codedObserverCuts','IU4102.Native.FixedDiagram.pairCriterion']:
   print('#check '+d+'\n#print axioms '+d,file=f)
  for d in ['IU4102.Native.ObserverDisagreement','IU4102.Native.SplitTests','IU4102.Native.ThreeTestObstruction','IU4102.Native.DirectCoverage','IU4102.Native.EndpointLift','IU4102.Native.FiniteDisagreement','IU4102.Native.ReachesThree','IU4102.Native.MeetsByIndex','IU4102.Native.ThreePullbacks','IU4102.Native.PairPullback','IU4102.Native.PairHit','IU4102.Native.PhysicalChart','IU4102.Native.IndependentChart','IU4102.Native.ResidualHit','IU4102.Native.ResidualMiss','IU4102.Native.HitsThroughout','IU4102.Native.MissesThroughout','IU4102.Native.ReferenceTail','IU4102.Native.ResidualPrefixes','IU4102.Native.GoodSection','IU4102.Native.OnPassingDiagrams','IU4102.Native.GenericAgreement','IU4102.Native.ComeagerCut','IU4102.Native.DiagramTests','IU4102.Native.DiagramDense','IU4102.Native.DiagramOpen','IU4102.Native.Near','IU4102.Native.DigitProfile','IU4102.Native.RichFibre','IU4102.Native.SnapMap','IU4102.Native.RichOver','IU4102.Native.LabelWire','IU4102.Native.AlignedDigits','IU4102.Native.CellPosition','IU4102.Native.ColumnBank','IU4102.Native.TrialCell','IU4102.Native.HeadMask','IU4102.Native.Displaced','IU4102.Native.ShiftStep','IU4102.Native.LinkedInputs','IU4102.Native.CodeMotion','IU4102.Native.LiftGraph','IU4102.Native.StreamMotion','IU4102.Native.Coupled','IU4102.Native.RawBelow','IU4102.Native.Observed','IU4102.Native.ChartRefinements','IU4102.Native.ComparisonWindow','IU4102.Native.PatternComparison','IU4102.Native.FullComparison','IU4102.Native.MiddleRealization','IU4102.Native.OuterSeed','IU4102.Native.HasMiddleBits','IU4102.Native.MiddleBit','IU4102.Native.WingBit','IU4102.Native.Incident','IU4102.Native.StableBit','IU4102.Native.DeniesBit','IU4102.Native.ChartTable','IU4102.Native.AllTable','IU4102.Native.TableValue','IU4102.Native.PhysicalWindow','IU4102.Native.MatchesRead','IU4102.Native.TripleAvoid','IU4102.Native.AvoidNode','IU4102.Native.ObserverTriangle','IU4102.Native.DualPattern','IU4102.Native.ThreeCharts','IU4102.Native.TripleSeed','IU4102.Native.JointSplit','IU4102.Native.Compared','IU4102.Native.Separate','IU4102.Native.SplitChart','IU4102.Native.KeepsWindow','IU4102.Native.Sampled','IU4102.Native.TripleLabels','IU4102.Native.WingLabels','IU4102.Native.CrossProjections','IU4102.Native.MiddleParts','IU4102.Native.FreeColumns','IU4102.Native.TrialCell','IU4102.Native.HoldsOn','IU4102.Native.Triangle','IU4102.Native.ReindexTriangle','IU4102.Native.ForcedBit','IU4102.Native.ForcedVector','IU4102.Native.JointVectors','IU4102.Native.VectorOn','IU4102.Native.WindowDecision','IU4102.Native.AnyHit','IU4101.Selects','IU4101.Core','IU4101.RangeInto','IU4101.ContinuousOn','IU4102.Native.PairSystem','IU4102.Native.PairSide','IU4102.Native.SharedLabels','IU4102.Native.ClassLabels','IU4102.Native.RawPairSpace','IU4102.Native.TypedPair','IU4102.Native.BankBelow','IU4102.Native.JointBanks','IU4102.Native.TreeAction','IU4102.Native.DiagramMove','IU4102.Native.SharedData','IU4102.Native.CrossBits','IU4102.Native.ExtraBits','IU4102.Native.ClassBits','IU4102.Native.PrefixCell','IU4102.Native.CoherentPrefix','IU4102.Native.BorelPermutation','IU4102.Native.FiniteRead','IU4102.Native.RowTest','IU4102.Native.Reindexed','IU4102.Native.IndexWindows','IU4102.Native.OrbitWindow','IU4102.Native.OnOrbit','IU4102.Native.SimplePrefix','IU4102.Native.ReadDiagrams','IU4102.Native.RawObservations','IU4102.Native.InfiniteUpper','IU4102.Native.RelativeCoding','IU4102.Native.OffsetHistory','IU4102.Native.OffsetStage','IU4102.Native.Aligned','IU4102.Native.InfiniteLower','IU4102.Native.RelativePlacing','IU4102.Native.FreeStage','IU4102.Native.FreeRun','IU4102.Native.ReadPair','IU4102.Native.LetterLink','IU4102.Native.FreeLinks','IU4102.Native.FreeAssembly','IU4101.Presentation','IU4103.PrefixGeometry','IU4101.Attained','IU4102.Native.CutPullback','IU4101.Simultaneous','IU4101.Common','IU4102.Native.PairRecoding','IU4102.Native.UniformTypes','IU4102.statement','IU4102.bounds','IU4102.Native.RawChart','IU4102.Native.OpenParam','IU4102.Native.JointReindexing','IU4102.Native.AlignedPair','IU4102.Native.RawMatch','IU4102.Native.ConstantWindow','IU4102.Native.StreamProduct','IU4102.Native.RealTests','IU4102.Native.RealOpen','IU4102.Native.RealDense','IU4102.Native.Passes','IU4102.Native.SameWord','IU4102.Native.RecodedClasses','IU4102.Native.StrictAt','IU4102.Native.ForkAt','IU4102.Native.FixedDiagram','IU4102.Native.CoordinatePlan','IU4102.Native.IndexedRawCylinder','IU4101.MapList','IU4101.Borel','IU4102.AD','IU4102.ZF','IU4102.rules','IU4102.legal','IU4102.adm','IU4102.cost','IU4102.carries']:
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
