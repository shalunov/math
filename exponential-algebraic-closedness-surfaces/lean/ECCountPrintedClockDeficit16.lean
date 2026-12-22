module
public import ECCountReadGraphDeficit16
public import ECCountTrueWallValues16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Algebra Metric Real AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem printed_clock_support (A:Rows k n)(B:DifferentialLeaf (OldRing q A))(g:LaurentOver (baseRing q A) b):
    (integralClock B (regularFast q A g)).coeff.support=g.coeff.support:=by
  rw [integral_support];ext i
  simp only [Finsupp.mem_support_iff]
  apply not_congr
  change (asOld q A) (g.coeff i)=0↔_
  constructor
  · intro h;exact Subtype.ext (congrArg (fun x:OldRing q A=>x.val.val) h)
  · intro h;rw [h,map_zero]
theorem printed_clock_graph (w:WeightedContact V)(A:Rows k n)(C:Rows b n)(B:DifferentialLeaf (OldRing q A))
    (g:LaurentOver (baseRing q A) b)(j:Fin 2):
    ∃d:Polynomial (OldRing q A), d≠0 ∧∀{t x T g₀},∀M:GraphDisc w A q t x j T g₀,∀s∈ball (0:ℂ) (1/(16*T^3)),
      M.p.poly d s≠0→valF B (fun i=>rowSlot q A (C i)) (integralClock B (regularFast q A g)) M.p s=
        physicalCut A C g (graph (restored w t (M.h s))):=by
  obtain ⟨d,dn,read⟩:=actual_integral_read A C B (regularFast q A g)
  refine ⟨d,dn,?_⟩;intro t x T g₀ M s hs nd
  have fit:=(M.onDisc s hs).2.2.2.2.2.2.1
  let z:=restored w t (M.h s)
  have f1:∀i,M.p.η s (rowSlot q A (C i))=lin (C i) z:=fun i=>fit (.inr (.inl (C i)))
  have f2:∀i,M.p.η s (oldSlot q A (.inl i))=joint A (graph z) i:=by
    intro i;cases i with
    | inl i=>exact fit (.inl (.inl i))
    | inr i=>exact fit (.inl (.inr i))
  exact (read M.p s z nd f1).trans (regularFast_read A C g (graph z) (expo_torus z) (M.p.η s) f2)
theorem printed_vec_hol (w:WeightedContact V)(A:Rows k n)(C:Rows b n)(g:LaurentOver (baseRing q A) b)
    {t:ℂ}{y:Vec 2}(tn:t≠0)(an:AnalyticAt ℂ w.s (t,y)):
    AnalyticAt ℂ (fun z=>physicalCut A C g (graph (restored w t z))) y:=by
  have join:=printed_hol w A C g t (toPhys y) tn (by simpa using an)
  have ap:AnalyticAt ℂ toPhys y:=((analyticAt_pi_iff.mp (analyticAt_id (𝕜:=ℂ) (z:=y))) 0).prod ((analyticAt_pi_iff.mp (analyticAt_id (𝕜:=ℂ) (z:=y))) 1)
  simpa [Function.comp_def,printedPlane] using join.comp ap
end EAC.ResultI.Weighted15.Block16
end
