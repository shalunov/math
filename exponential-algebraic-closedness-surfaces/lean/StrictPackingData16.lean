module
public import StrictRootPackingCollar16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1700000
open Set Filter Topology Algebra MvPolynomial Metric Real Function MeromorphicOn MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread StrictCone StrictCone.Freeze15 EACJensen16.Raw16 EACJensen16.OldGrowth Divisor16 Phase15
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
abbrev LocalPack (w:WeightedContact V)(A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q (noneRows n)) k)(g:LaurentOver (baseRing q A) m)(ε:ℝ)(U:Set (ℂ×Vec 2))(O:Set (Vec 3))(cap:ℕ):Prop:=
    ∀(t:ℂ),t≠0→‖t‖≤1→∀(N:ℕ)(B:DifferentialLeaf (OldRing q A))(P:LaurentRing (Clock.T B.L) m)(S:Set PhysPlane),
      let F:=printedPlane w (noneRows n) A f t;let G:=printedPlane w A C g t
      let Z:=fun y:PhysPlane=>(residualPresentation A B P).atPoint C t (restored w t (pairVec y))
      ∀{l:ℕ}(x:Fin l→Vec 2),Injective x→
      (∀i,Fin.cons t (x i)∈O ∧(t,x i)∈U ∧0<fullMass F G (toPhys (x i)) ∧ AnalyticAt ℂ w.s (t,x i))→
      (∀i,∃(j:Fin 2)(T:ℝ),0<T ∧∃M:GraphDisc w A q t (x i) j T (fixedMark w A (rawSlow A f) t),∃r:ℝ,
        (N:ℤ)≤∑ᶠz,divisor (fun z=>(residualPresentation A B P).atPoint C t (restored w t (M.h z))) (closedBall 0 r) z ∧
        ∀z∈closedBall (0:ℂ) r,z∈ball (0:ℂ) (1/(16*T^3)) ∧ AnalyticAt ℂ w.s (t,M.h z) ∧dist (M.h z) (x i)≤ε*‖t‖^w.b ∧
          (t,M.h z)∈U ∧toPhys (M.h z)∈S)→
      (N:ℝ≥0∞)*(∑i,(fullMass F G (toPhys (x i)):ℝ≥0∞))≤(cap:ℝ≥0∞)*fullRegionMass F Z S
end EAC.ResultI.Weighted15.Block16
end
