module

public import SKOriginalDrivenEigenframe

@[expose] public section


noncomputable section
open Set Filter Finset
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem realSpectralHeat_mode [DecidableEq I] (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C t : ℝ}
    (hC : ∀i,-C≤ell i) (ht : 0≤t) (i : I) :
    realSpectralHeat b ell hC ht (b i) = Real.exp (-t*ell i) • b i := by
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [realSpectralHeat_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,b.repr_self]
  by_cases h : j=i
  · subst j
    rfl
  · rw [lp.single_apply_ne _ _ _ h,mul_zero,mul_zero]

variable {J : Type*} [Fintype J]

def zeroPoint (Ω : J→ℝ) : ℝ := ∑ j,Ω j/2

private theorem zeroPoint_crosswalk (Ω : J→ℝ) (q : J→ℕ) :
    freeWeight Ω q=(∑ j,Ω j*(q j : ℝ))+zeroPoint Ω := by
  unfold freeWeight zeroPoint
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem finiteMode_heat_single {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z)=finiteSpatialLp hΩ z) (q : J→ℕ) :
    U.symm (finiteFreeHeatOp hΩ ht (U (lp.single 2 q 1))) =
      Real.exp (-t*freeWeight Ω q) • lp.single 2 q 1 := by
  apply lp.ext
  funext r
  rw [finiteMode_heat_exact hΩ ht U hU,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : r=q
  · subst r
    rfl
  · rw [lp.single_apply_ne _ _ _ h,mul_zero,mul_zero]

private theorem sector_SpectralHeat_Weyl {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (g : J→ℝ) (s : Bool)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z)=finiteSpatialLp hΩ z) (x : FiniteBathFock J) :
    realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
        (drivenEigenvalue_lower hΩ g) ht.le (displacedSpin Ω g s x) =
      Real.exp (t*zeroPoint Ω) • originalSpinPlace s
        (U.symm (finiteDrivenHeatOp hΩ ht (physicalSpinForce Ω g s)
          (U (fockWeyl (physicalSpinShift Ω g s) x)))) := by
  let W := (fockWeyl (physicalSpinShift Ω g s)).toContinuousLinearEquiv.toContinuousLinearMap
  let E := U.toContinuousLinearEquiv.toContinuousLinearMap
  let F := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P := originalSpinPlaceL (J:=J) s
  let V := realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
        (drivenEigenvalue_lower hΩ g) ht.le
  let D := finiteDrivenHeatOp hΩ ht (physicalSpinForce Ω g s)
  let A := V.comp (P.comp W)
  let B := Real.exp (t*zeroPoint Ω) • (P.comp (F.comp (D.comp (E.comp W))))
  suffices h : A=B from congrArg (fun T : FiniteBathFock J→L[ℝ] SKFock.Fock J => T x) h
  apply finiteBath_map_eq_of_single
  intro q
  change V (drivenMode Ω g (s,q)) =
    Real.exp (t*zeroPoint Ω) • P (U.symm (D (U (fockWeyl (physicalSpinShift Ω g s) (lp.single 2 q 1)))))
  rw [←originalDrivenBasis_at]
  change realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
        (drivenEigenvalue_lower hΩ g) ht.le (originalDrivenBasis Ω g (s,q)) = _
  rw [realSpectralHeat_mode,originalDrivenBasis_at]
  unfold D
  rw [finiteDriven_matches_weyl hΩ ht U hU,physicalSpinDisplacement hΩ,
    LinearIsometryEquiv.symm_apply_apply,finiteMode_heat_single hΩ ht U hU,map_smul,map_smul,map_smul,
    smul_smul,smul_smul]
  change Real.exp (-t*drivenEigenvalue Ω g (s,q)) • drivenMode Ω g (s,q)=
    (Real.exp (t*zeroPoint Ω)*Real.exp (∑ j,
      t*(physicalSpinForce Ω g s j)^2/(2*(Ω j)^2))*Real.exp (-t*freeWeight Ω q)) • drivenMode Ω g (s,q)
  have hE (j : J) : t*(physicalSpinForce Ω g s j)^2/(2*(Ω j)^2) = t*(g j^2/Ω j) := by
    rw [mul_div_assoc,physicalSpinForce_shift_energy hΩ]
  simp_rw [hE]
  rw [←Finset.mul_sum,mul_assoc,←Real.exp_add,←Real.exp_add,zeroPoint_crosswalk]
  unfold drivenEigenvalue physicalElastic
  congr 2
  ring

/-- The true original normal-ordered diagonal spin-oscillator heat in its
complete genuine eigenbasis equals the physical spatial driven kernel on
each original spin section. Its unreduced zero-point multiplier is visible. -/
theorem original_diagonal_heat_at_spin {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (g : J→ℝ) (s : Bool)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z)=finiteSpatialLp hΩ z) (x : FiniteBathFock J) :
    realSpectralHeat (originalDrivenBasis Ω g) (drivenEigenvalue Ω g)
      (drivenEigenvalue_lower hΩ g) ht.le (originalSpinPlace s x) =
      Real.exp (t*zeroPoint Ω) • originalSpinPlace s
        (U.symm (finiteDrivenHeatOp hΩ ht (physicalSpinForce Ω g s) (U x))) := by
  have h := sector_SpectralHeat_Weyl hΩ ht g s U hU ((fockWeyl (physicalSpinShift Ω g s)).symm x)
  unfold displacedSpin at h
  rw [LinearIsometryEquiv.apply_symm_apply,originalSpinPlaceL_apply] at h
  exact h

#print axioms original_diagonal_heat_at_spin
end SK.PhysicalRenewal.Mehl
