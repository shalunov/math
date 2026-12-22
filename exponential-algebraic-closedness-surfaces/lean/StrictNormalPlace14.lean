module
public import Place
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.NoetherNormalization
@[expose] public section
noncomputable section
open Set Polynomial Algebra
open scoped Classical
namespace EAC.ResultI.Normal14
variable {R S : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra ℂ R] [Algebra ℂ S] [Algebra R S]
    [IsScalarTower ℂ R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]

/-- Every complex root of the specialized minimal polynomial lifts to an
actual point of the finite cover, even when the source point is ramified. -/
theorem lift_minroot (a : S) (σ : R →ₐ[ℂ] ℂ) (v : ℂ)
    (hv : (minpoly R a).eval₂ σ.toRingHom v = 0) :
    ∃ τ : S →ₐ[ℂ] ℂ, (∀ u : R, τ (algebraMap R S u) = σ u) ∧ τ a = v := by
  let T := Algebra.adjoin R ({a} : Set S)
  have ha : IsIntegral R a := Algebra.IsIntegral.isIntegral a
  let m := minpoly R a
  let e := minpoly.equivAdjoin ha
  let f := AdjoinRoot.liftAlgHom m σ v hv
  let ρ : T →ₐ[ℂ] ℂ := f.comp (e.symm.toAlgHom.restrictScalars ℂ)
  have gen : e (AdjoinRoot.root m) = (⟨a,Algebra.subset_adjoin (mem_singleton a)⟩ : T) := by
    apply Subtype.ext
    simp [e,minpoly.equivAdjoin,AdjoinRoot.Minpoly.toAdjoin,m,AlgEquiv.ofBijective_apply]
  have hb (t : R) : ρ (algebraMap R T t) = σ t := by
    change f (e.symm (algebraMap R T t)) = _
    rw [e.symm.commutes]
    exact AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hg : ρ (⟨a,Algebra.subset_adjoin (mem_singleton a)⟩ : T) = v := by
    rw [← gen]
    change f (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  let _ : Algebra.IsIntegral T S := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := R) x).tower_top⟩
  obtain ⟨τ,hτ⟩ := integral_lift S (show Function.Injective (algebraMap T S) from Subtype.val_injective) ρ
  have comm (s : ℂ) : τ (algebraMap ℂ S s) = s := by
    rw [IsScalarTower.algebraMap_apply ℂ T S]
    exact (hτ _).trans (ρ.commutes s)
  refine ⟨{τ with commutes' := comm},fun u => ?_,?_⟩
  · change τ (algebraMap R S u) = _
    rw [IsScalarTower.algebraMap_apply R T S]
    exact (hτ _).trans (hb u)
  · change τ a = v
    exact (hτ (⟨a,Algebra.subset_adjoin (mem_singleton a)⟩ : T)).trans hg
end EAC.ResultI.Normal14
end
