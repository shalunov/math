module
public import ECCountOriginalBadSmall16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem fullMass_off_test {F G:Plane→ℂ}{p:Plane}(nz:G p≠0):fullMass F G p=0:=by
  unfold fullMass
  split
  next h=>
    let A:FullPointNormalization F p:=h.some
    change (∑i,(analyticOrderAt (G∘A.branch i) 0).toNat)=0
    apply Finset.sum_eq_zero;intro i _
    rw [analyticOrderAt_eq_zero.mpr (.inr (by simpa only [Function.comp_apply,A.br0] using nz))];rfl
  next=>rfl
theorem restrict_region {F G:Plane→ℂ}{X Z:Set Plane}
    (hit:∀x∈X,F x=0→G x=0→x∈Z):fullRegionMass F G X≤fullRegionMass F G Z:=by
  classical
  let m:=fun x=>(fullMass F G x:ℝ≥0∞)
  change (∑'x:X,m x.val)≤(∑'x:Z,m x.val)
  rw [tsum_subtype X m,tsum_subtype Z m]
  apply ENNReal.tsum_le_tsum;intro x
  by_cases a:x∈X
  · rw [indicator_of_mem a]
    by_cases b:x∈Z
    · rw [indicator_of_mem b]
    · rw [indicator_of_notMem b]
      by_cases fx:F x=0
      · have gx:G x≠0:=fun gx=>b (hit x a fx gx)
        simp [m,fullMass_off_test gx]
      · simp [m,fullMass_off fx]
  · rw [indicator_of_notMem a];exact bot_le
def keptZone (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(p:Presentation n k)(s γ Y:ℝ):Set Plane:=
  {x|pairVec x∈ball (imagCenter v) s ∧Real.exp (-(γ*Y^w.a))≤‖vectorRead (fixedMark w A p) Y x‖}
def keptPositive (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n)
    (F:LaurentOver (baseRing q (noneRows n)) k)(G:LaurentOver (baseRing q A) b)(s:ℝ):Prop:=
  ∃c:ℝ,0<c ∧∀p:Presentation n k,properDepth (q:=q) A p→∃γ:ℝ,∃ᶠY:ℝ in atTop,
     ENNReal.ofReal (c*(Y^w.a*Y^w.b))≤fullRegionMass (printedPlane w (noneRows n) A F (chartClock Y))
       (printedPlane w A C G (chartClock Y)) (keptZone w v A p s γ Y)
end EAC.ResultI.Weighted15.Divisor16
end
