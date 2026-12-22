module
public import StrictFirstPencilPitch16
public import StrictTransverseCharge16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeromorphicOn MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 StrictCone StrictCone.Freeze15 Divisor16 Phase15
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def pencilPoint (c u a:ℂ)(s:ℂ):Plane:=pencilLift c u (a+s)
theorem pencil_pack (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))
    (A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(c:ℂ):
    ∃ε>0,∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧∃O∈𝓝 (Freeze15.center v),IsOpen O ∧∃B:ℕ,
    ∀t:ℂ,t≠0→‖t‖≤1→∀u:ℂ,∀{g:ℕ}(x:Fin g→ℂ),Injective x→
      (∀i,vecClock (t,pencilLift c u (x i))∈O)→(∀i,(t,pairVec (pencilLift c u (x i)))∈U)→
      let m:=fun i=>(analyticOrderAt (printedPlane w (noneRows n) A f t∘pencilLift c u) (x i)).toNat
      ∀Z:Plane→ℂ,∀S:Set Plane,(∀p∈S,(t,pairVec p)∈U)→∀N:ℕ,∀r:Fin g→ℝ,
      (∀i,0<m i)→(∀i,(N:ℤ)≤∑ᶠs,divisor (Z∘pencilPoint c u (x i)) (closedBall 0 (r i)) s)→
      (∀i,AnalyticOnNhd ℂ (Z∘pencilPoint c u (x i)) (closedBall 0 (r i)))→
      (∀i,∀s∈closedBall (0:ℂ) (r i),pencilPoint c u (x i) s∈S ∧dist (pairVec (pencilLift c u (x i))) (pairVec (pencilPoint c u (x i) s))≤ε*‖t‖^w.b)→
      (N:ℝ≥0∞)*(∑i,(m i:ℝ≥0∞))≤(B:ℝ≥0∞)*fullRegionMass (pencilEq c u) Z S:=by
  classical
  obtain ⟨ε,ep,U,un,op,O,onb,oo,B,cap⟩:=pencil_cap w v vi code A f c
  refine ⟨ε,ep,U,un,op,O,onb,oo,B,?_⟩
  intro t nt bt u g x xi xo xu m Z S zone N r mp many test where_
  let γ(i:Fin g):=pencilPoint c u (x i)
  let τ(i:Fin g)(y:Plane):=y.2-x i
  let qual(i:Fin g)(y:Plane):Prop:=dist (pairVec (pencilLift c u (x i))) (pairVec y)≤ε*‖t‖^w.b
  apply charge_to_full_total (pencilEq c u) Z γ τ r N B m S many test qual _ _
  · intro i s mem;have hs:=(divisor (Z∘γ i) _).supportWithinDomain mem
    obtain ⟨inc,dst⟩:=where_ i s hs
    refine ⟨by dsimp [τ,γ,pencilPoint,pencilLift];ring,inc,dst,by dsimp [γ,pencilPoint,pencilEq,pencilLift];ring,
      (analyticAt_fst.add (analyticAt_const.mul analyticAt_snd)).sub analyticAt_const,analyticAt_snd.sub analyticAt_const,?_,?_⟩
    · exact (analyticAt_const.sub (analyticAt_const.mul (analyticAt_const.add analyticAt_id))).prod (analyticAt_const.add analyticAt_id)
    · apply Filter.Eventually.of_forall;intro p (h:pencilEq c u p=0);ext <;> simp [γ,τ,pencilPoint,pencilLift,pencilEq] at * <;> linear_combination -h
  · intro p pS keep active
    let sel:=Finset.univ.filter (fun i:Fin g=>keep i=true)
    let I:=↥sel
    let x':I→ℂ:=fun i=>x i.val
    have inj:Injective x':=fun i j h=>Subtype.ext (xi h)
    have lim:=cap t nt bt (pairVec p) (zone _ pS) u I x' inj (fun i=>xo i.val) (fun i=>xu i.val)
      (fun i=>active _ (Finset.mem_filter.mp i.property).2) (fun i=>mp i.val)
    change (∑i:I,m i.val)≤B at lim
    change (∑i:↥sel,m i.val)≤B at lim
    rw [Finset.sum_coe_sort sel m] at lim
    simpa only [sel,Finset.sum_filter] using lim
end EAC.ResultI.Weighted15.Block16
end

