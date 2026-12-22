module
public import RelativeCurvePlace14

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra ℂ R] [Algebra R K]
    [Algebra ℂ K] [IsScalarTower ℂ R K] [FaithfulSMul R K] {ι : Type} [Fintype ι]

/-- One principal base open works for every choice of specialization into
    a field, simultaneously for the entire finitely generated algebra. The
    target curve field is built rather than assumed, and has no larger
    transcendence degree than the supplied field-valued base point.
    Additional exclusions are allowed by including their generic inverses
    among the finite generators. -/
theorem finite_curve_spread (z : ι → K) (alg : ∀ i, IsAlgebraic R (z i)) :
    ∃ d : R, d ≠ 0 ∧ ∀ (T : Type) [Field T] [Algebra ℂ T] (σ : R →ₐ[ℂ] T),
      σ d ≠ 0 → ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L)
        (φ : Algebra.adjoin R (range z) →ₐ[ℂ] L),
        Algebra.trdeg ℂ L ≤ Algebra.trdeg ℂ T ∧
        ∀ a : R, φ (algebraMap R _ a) = 0 ↔ σ a = 0 := by
  classical
  choose den nonzero hint using fun i => (alg i).exists_integral_multiple
  let d := ∏ i, den i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonzero i
  let A := Localization.Away d
  have hunit : IsUnit (algebraMap R K d) := isUnit_iff_ne_zero.mpr (by simpa using (FaithfulSMul.algebraMap_injective R K).ne hd)
  let κ := IsLocalization.Away.lift (S := A) d hunit
  let _ : Algebra A K := κ.toAlgebra
  have comm (a : R) : κ (algebraMap R A a) = algebraMap R K a := IsLocalization.Away.lift_eq d hunit a
  let _ : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun x => (comm x).symm
  let _ : IsScalarTower ℂ A K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply ℂ R A,← IsScalarTower.algebraMap_apply R A K,← IsScalarTower.algebraMap_apply ℂ R K]
  have injκ : Function.Injective κ := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d) κ).mpr
    intro x y
    rw [comm,comm]
    exact ⟨fun e => congrArg _ (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hd) e),
      fun e => congrArg _ ((FaithfulSMul.algebraMap_injective R K) e)⟩
  let S := integralClosure A K
  let _ : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun _ _ h => injκ (congrArg ((↑) : S → K) h))
  have hz (i : ι) : z i ∈ S := by
    have hu : IsUnit (algebraMap R A (den i)) := IsLocalization.Away.isUnit_of_dvd d (Finset.dvd_prod_of_mem den (Finset.mem_univ i))
    let u := hu.unit
    have hi : IsIntegral A (den i • z i) := (hint i).tower_top
    have h1 : IsIntegral A (algebraMap A K ((u⁻¹ : Aˣ) : A)) := isIntegral_algebraMap
    have e : algebraMap A K ((u⁻¹ : Aˣ) : A) * (den i • z i) = z i := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K, ← mul_assoc, ← map_mul]
      change algebraMap A K (((u⁻¹:Aˣ):A)*(u:A)) * z i = _
      rw [Units.inv_mul,map_one,one_mul]
    exact e ▸ h1.mul hi
  have incl : Algebra.adjoin R (range z) ≤ S.restrictScalars R :=
    Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact hz i)
  let j : Algebra.adjoin R (range z) →ₐ[ℂ] S :=
    { toFun := fun x => ⟨x.val,incl x.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' c := by apply Subtype.ext; rfl }
  refine ⟨d,hd,fun T _ _ σ hs => ?_⟩
  let τ := IsLocalization.Away.liftAlgHom (S := A) d (isUnit_iff_ne_zero.mpr hs)
  obtain ⟨L,_,_,φ,bound,ker⟩ := integral_curve_lift (S := S) τ
  refine ⟨L,inferInstance,inferInstance,φ.comp j,bound,fun a => ?_⟩
  have e : j (algebraMap R (Algebra.adjoin R (range z)) a) = algebraMap A S (algebraMap R A a) := by
    apply Subtype.ext
    exact (comm a).symm
  rw [AlgHom.comp_apply,e]
  exact (ker _).trans (by simp [τ])

end EAC.ResultI.Count.HP.Path.Relative
end
