module
public import StrictFirstPeakEnvelope16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k m:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime]
theorem peak_marks (P:LaurentRing (Jfield V) k)(h g extra:Ring w)(marks:Fin m→Ring w×Ring w):
    ∃pol:Finset (Ring w),h∈pol ∧g∈pol ∧extra∈pol ∧(∀i,(marks i).1∈pol∧(marks i).2∈pol)∧
    ∀{c z s D},(∀p∈pol,‖atom w c z p s‖≤exp D ∧(p≠0→exp (-D)≤‖atom w c z p s‖))→CoeffSafe w c z P s D:=by
  classical
  let v(r):=Qread w (P.coeff r)
  let pairs:=P.coeff.support.biUnion (fun r=>{(v r).num,(v r).den})
  let pol:Finset (Ring w):={h,g,extra}∪((Finset.univ.image (fun i=>(marks i).1)∪Finset.univ.image (fun i=>(marks i).2))∪pairs)
  refine ⟨pol,by simp [pol],by simp [pol],by simp [pol],fun i=>by simp [pol],?_⟩
  intro c z s D bound r hr;have ban(p)(hp:p∈pairs):p∈pol:=Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have num: (v r).num∈pairs:=Finset.mem_biUnion.mpr ⟨r,hr,by simp⟩
  have den: (v r).den∈pairs:=Finset.mem_biUnion.mpr ⟨r,hr,by simp⟩
  exact ⟨(bound _ (ban _ num)).1,(bound _ (ban _ den)).2 (v r).den_ne,(bound _ (ban _ den)).1⟩
theorem safe_hol (c:ℂ)(z:Vec 3)(s:ℂ)(B:Rows k n)(P:LaurentRing (Jfield V) k)(D:ℝ)
    (ha:∀p,AnalyticAt ℂ (atom w c z p) s)(hp:∀r,AnalyticAt ℂ (phase w c z B r) s)(rows:CoeffSafe w c z P s D):
    AnalyticAt ℂ (physicalValue w c z B P) s:=by
  apply Finset.analyticAt_fun_sum;intro r hr
  exact ((ha _).div (ha _) (norm_ne_zero_iff.mp ((exp_pos _).trans_le (rows r hr).2.1).ne')).mul (hp r).cexp
end EAC.ResultI.Weighted15.Leaf16.First
end
