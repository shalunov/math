module
public import ECCountMarkedDeficitZero16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
variable {w:WeightedContact V}{A:Rows k n}{t:ℂ}{x:Vec 2}{j:Fin 2}{T:ℝ}{g:Vec 2→ℂ}
theorem ResidualPresentation.deficit_transport {B:DifferentialLeaf (OldRing q A)}{P:LaurentRing (Clock.T B.L) b}
    (L:ResidualPresentation A B P)(M:GraphDisc w A q t x j T g)(C:Rows b n){r:ℝ}(sub:r≤1/(16*T^3))
    (nz:∀s∈ball (0:ℂ) r,∀a∈P.coeff.support,M.p.poly (displayTime B (P.coeff a)).den s≠0)
    (s:ℂ)(hs:s∈ball (0:ℂ) r):
    let Q:=fun z=>L.atPoint C t (restored w t (M.h z))
    let f:=valF B (fun i=>rowSlot q A (C i)) P M.p
    (Q s=0 ↔ f s=0) ∧ (analyticOrderAt Q s=⊤ ↔ analyticOrderAt f s=⊤) ∧ g (M.h s)=0 ∧
      dist (M.h s) x≤2*T*‖s‖:=by
  intro Q f
  let u:=M.p.poly (residueDen B P)
  have eq(a:ℂ)(ha:a∈ball 0 r):Q a=u a*f a:=L.actual C t _ M.p a M.clock (M.onDisc a (ball_subset_ball sub ha)).2.2.2.2.2.2.1 (nz a ha)
  have unit(a:ℂ)(ha:a∈ball 0 r):u a≠0:=by
    let φ:=Polynomial.eval₂RingHom (M.p.η a).toRingHom M.p.clock
    change φ (∏i∈P.coeff.support,(displayTime B (P.coeff i)).den)≠0
    rw [map_prod];exact Finset.prod_ne_zero_iff.mpr (nz a ha)
  have iff0(a:ℂ)(ha:a∈ball 0 r):Q a=0 ↔ f a=0:=by rw [eq a ha,mul_eq_zero];simp only [unit a ha,false_or]
  have facts:=M.onDisc s (ball_subset_ball sub hs)
  refine ⟨iff0 s hs,?_,facts.2.2.2.1,facts.2.2.2.2.1⟩
  rw [analyticOrderAt_eq_top,analyticOrderAt_eq_top];apply Filter.eventually_congr
  filter_upwards [isOpen_ball.mem_nhds hs] with z hz;exact iff0 z hz
theorem adapted_height_read (M:GraphDisc w A q t x j T g)(C:Rows b n)(α:Row b)(s:ℂ)(hs:s∈ball (0:ℂ) (1/(16*T^3))):
    M.p.η s (weightArg (fun i=>rowSlot q A (C i)) α)=lin α (addMap C (restored w t (M.h s))):=by
  simp only [weightArg,map_sum,map_zsmul,lin,addMap]
  apply Finset.sum_congr rfl;intro i _
  rw [zsmul_eq_mul];congr 1
  exact (M.onDisc s hs).2.2.2.2.2.2.1 (.inr (.inl (C i)))
end EAC.ResultI.Weighted15.Block16
end
