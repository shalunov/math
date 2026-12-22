module
public import StrictPrincipalDense14
public import RelativeGenericField14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Algebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Normal14
open Count.HP.Path.Relative
variable {n d : ℕ} {V : Set (Point n)}
variable {K : Type} [Field K] [Algebra ℂ K]

def genericAffineEquiv {q : (Point n → ℂ) →ₐ[ℂ] K} (hq : Generic V q) :
    RegularRing V ≃ₐ[ℂ] Algebra.adjoin ℂ (ran q coords) := by
  let ξ (i : Coord n) := q (fun t=>coords t i)
  let φ := aeval (R := ℂ) ξ
  have ker : vanishing V = RingHom.ker φ.toRingHom := by
    ext P
    change (∀ p∈V,eval (coords p) P=0) ↔ aeval ξ P = 0
    rw [← q_eval q coords]
    exact ⟨hq.1 _,hq.2 _ (poly_eval P)⟩
  exact ((Ideal.quotientEquivAlgOfEq ℂ ker).trans (Ideal.quotientKerEquivRange φ)).trans
    (Subalgebra.equivOfEq _ _ (MvPolynomial.aeval_range ξ))

theorem regularRing_degree (hc : ClosedG V) (hi : Irred V) (fold : Fold V) :
    Algebra.trdeg ℂ (RegularRing V) = n := by
  apply with_generic hi
  intro L _ _ _ q hq
  let e := genericAffineEquiv hq
  have eq : trdeg ℂ (RegularRing V) = trdeg ℂ (Algebra.adjoin ℂ (ran q coords)) :=
    le_antisymm (trdeg_le_of_injective e.toAlgHom e.injective) (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
  rw [eq]
  obtain ⟨b,hb⟩ := exists_isTranscendenceBasis ℂ (Algebra.adjoin ℂ (ran q coords))
  have hb' := hb.algebraMap_comp (A := totalField q)
  rw [← hb.cardinalMk_eq_trdeg,hb'.cardinalMk_eq_trdeg]
  exact totalField_degree hq hc fold

theorem normalization_dim (hc : ClosedG V) (hi : Irred V) (fold : Fold V)
    (g : BP d →ₐ[ℂ] RegularRing V) (inj : Function.Injective g) (ig : g.toRingHom.IsIntegral) :
    d=n := by
  have _ : (vanishing V).IsPrime := vanishing_prime hi
  let _ : Algebra (BP d) (RegularRing V) := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (BP d) (RegularRing V) := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let _ : FaithfulSMul (BP d) (RegularRing V) := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  let _ : Algebra.IsIntegral (BP d) (RegularRing V) := ⟨ig⟩
  obtain ⟨b,hb⟩ := exists_isTranscendenceBasis ℂ (BP d)
  have hb' := hb.algebraMap_comp (A := RegularRing V)
  have e := hb.cardinalMk_eq_trdeg.symm.trans hb'.cardinalMk_eq_trdeg
  simpa [BP,regularRing_degree hc hi fold] using e

theorem principal_of_ring {R : Point n → Prop} (a : RegularRing V) (hn : a≠0)
    (good : ∀ p (hp : p∈V), residueEval p hp a ≠ 0 → R p) :
    ∃ f, Principal V R f := by
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨fun x=>eval x P,poly_eval P,?_,fun p hp h => good p hp h⟩
  by_contra! h
  exact hn (Ideal.Quotient.eq_zero_iff_mem.mpr (show P∈vanishing V from h))

theorem vars_generate : Algebra.adjoin ℂ (range (var V)) = ⊤ := by
  have e : aeval (R := ℂ) (var V) = Ideal.Quotient.mkₐ ℂ (vanishing V) := by
    apply MvPolynomial.algHom_ext
    intro i; rw [aeval_X]; rfl
  rw [← MvPolynomial.aeval_range,e]
  apply Algebra.eq_top_iff.mpr
  intro x
  exact Ideal.Quotient.mk_surjective x

end EAC.ResultI.Normal14
end
