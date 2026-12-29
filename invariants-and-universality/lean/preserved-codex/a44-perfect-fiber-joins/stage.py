"""Stage pinned IU dependencies and the needed random-slice subgraph, in a fresh build directory."""
from pathlib import Path
import re, csv, hashlib
iu = Path('deps/iu')
kh = Path('deps/martin-1d5f4e90c817d68f1bb496a51b6c5e58f2acfbcd')
rows = {e['module']:e for e in csv.DictReader(next(iu.glob("preserved-codex/a41*/receipts/source-order.tsv")).open(), delimiter='\t')}
def path(m): return m.replace('.','/')
def target(m): return 'obj/'+path(m)+'.olean'
done={}
def visit(m):
 if m in done: return
 if m.startswith("Martin."):
  src = (kh/(path(m)+'.lean')).read_text()
  if m=="Martin.Computability.EncodableTree":
   src=src.replace("public import Mathlib\n","public import Mathlib.Tactic\npublic import Mathlib.Data.Nat.Pairing\n")
  if m=="Martin.Recovery":
   src=src.split("/-- Sections 8 and 9 combined")[0]+"end Martin.RandomSlice\n"
  if m=="Martin.DenseCoding":
   src=src.replace("Primrec.list_sum (Primrec.list_map Primrec.id (hw.comp Primrec.snd).to₂)",'''(Primrec.list_foldr (Primrec.list_map Primrec.id (hw.comp Primrec.snd).to₂)
      (Primrec.const 0) (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l => by
          dsimp
          induction (l.map weight) <;> simp_all''')
  if m=="Martin.Concentration":
   src=src.replace("      exact ⟨fun _ => trivial, fun _ => by","      exact propext ⟨fun _ => trivial, fun _ => by")
  if m=="Martin.Escape":
   src=src.replace("    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩","    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩")
  if m in ("Martin.PredictionBound","Martin.BlockChain"):
   ls=src.splitlines(True)
   for j in ([338,475] if m=="Martin.PredictionBound" else [165]): ls[j-1]=ls[j-1].replace("refine ⟨","refine propext ⟨")
   src=''.join(ls)
  if m=="Martin.BlockLaw":
   src=src.replace("(hf.sub hg).abs","(by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf.sub hg).norm)")
  if m=="Martin.Projection":
   src=src.replace("(((measurable_actual_bits hy j).sub measurable_const).abs)","(by simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((measurable_actual_bits hy j).sub (measurable_const (a := d j))).norm)")
  if m=="Martin.Conditioning":
   src=src.replace("(((hp.measurable j).sub ((hq.measurable j).comp hg)).abs)", "(by simpa only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs] using ((hp.measurable j).sub ((hq.measurable j).comp hg)).norm)")
  if m=="Martin.RandomSlice":
   src=src.split('/-- The cone alternative')[0].replace("public import Martin.Determinacy.Cone","")+"".join(src.splitlines(True)[111:117])+"end Martin.RandomSlice\n"
  deps = re.findall(r'^(?:(?:public|private) )?import (Martin\.[\w.]+)', src, re.M)
 elif m in ['Arithmetic','Native','Manthe.Joins','Manthe.Cone','Manthe.History','Manthe.Adapter']:
  src=(iu/'preserved-pro/9416/src'/(path(m)+'.lean')).read_text()
  if m=='Arithmetic':
   # The stand-alone source inlines Mathlib.PFun through Nat.RecursiveIn.
   # Import the pinned Mathlib declarations once so KH and IU interoperate.
   src='import Mathlib.Computability.RecursiveIn\n' + ''.join(src.splitlines(True)[:1107]+src.splitlines(True)[1234:])
  deps=[x for x in re.findall(r'^import ([\w.]+)',src,re.M) if not x.startswith(('Mathlib.','Lean.'))]
 elif m=='IUA41Degrees':
  def read(i):
   e=rows[i]
   s=(iu/e['path'].split('invariants-and-universality/lean/')[1]).read_bytes()
   assert hashlib.sha256(s).hexdigest()==e['sha256']
   return s.decode()
  raw=read('PrintedRawComparisons842Aggregate').splitlines(True)
  deg=read('IUPrintedDegreeLaws855Fused').splitlines(True)
  a41=read(m)
  src='''import Manthe.Joins
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open Set Function Part
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.SharpUpper
namespace InvariantsUniversality.Chapter8.RawRepresentations
universe v
'''+raw[18]+'''end InvariantsUniversality.Chapter8.RawRepresentations
namespace InvariantsUniversality.Chapter8.RawBudgetGame
'''+raw[114]+'''end InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
'''+''.join(deg[16423:16453])+''.join(deg[17884:17891])+'''
end InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.DegreeObstructions
noncomputable section
namespace IUA41
'''+a41[a41.index('abbrev Degree'):a41.index('  convert compilesTape_measurable')]+'''  exact actualPhysicalTapeReducibility_borel.preimage (hp.prodMk hq)

'''+a41[a41.index('theorem degree_borel'):a41.index('  simp_rw [same]')]+'''  simp_rw [actualDegree_eq_iff]
  exact (reduce_borel hp hq).inter (reduce_borel hq hp)

'''+a41[a41.index('abbrev pair '):a41.index('theorem upper_finite')]+'''end IUA41
'''
  deps=['Manthe.Joins']
 elif m in rows:
  e = rows[m]
  src = (iu/e['path'].split('invariants-and-universality/lean/')[1]).read_bytes()
  assert hashlib.sha256(src).hexdigest()==e['sha256'], m
  src=src.decode()
  deps=[x for x in e['direct_imports'].split(',') if x in rows]
 else:
  src = (iu/'marked'/(path(m)+'.lean')).read_text()
  deps = re.findall(r'^(?:(?:public|private) )?import (Tau\w+)', src,re.M)
 for x in deps: visit(x)
 done[m]=deps
 dest=Path('vendor')/(path(m)+'.lean')
 dest.parent.mkdir(exist_ok=True,parents=True)
 Path(target(m)).parent.mkdir(exist_ok=True,parents=True)
 if not dest.exists() or dest.read_text()!=src: dest.write_text(src)
for m in ['TauKU','TauMeagre','IUA41Degrees','Martin.Measure.Coin','Martin.RandomSlice','IU1073Cone','Martin.ExpansionEnd']: visit(m)
Path('logs').mkdir(exist_ok=True)
with open('public.mk','w') as f:
 print('all:', *map(target,done), file=f)
 for m,d in done.items():
  print(target(m)+': vendor/'+path(m)+'.lean',*map(target,d),file=f)
  print('\t@echo',m,'&& cd vendor && lean --trust=0 -j1 -o ../$@ '+path(m)+'.lean >../logs/'+m+'.log 2>&1',file=f)
print(len(done))
