module

public import SKOriginalDiagonalHeatMatch
public import SKOriginalThermalTrace
public import SKPhysicalKernelHS

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

private theorem occupation_single_place (s : Bool) (q : J→ℕ) :
    originalSpinPlace s (lp.single 2 q 1) =
      (lp.single (E:=fun _ : SKFock.Index J => ℝ) 2 (s,q) 1 : SKFock.Fock J) := by
  apply lp.ext
  funext r
  rcases r with ⟨r,p⟩
  by_cases hr : r=s
  · subst r
    simp [originalSpinPlace_at,Pi.single_apply]
  · simp [originalSpinPlace_at,hr]

private theorem physical_bath_hs_trace {Ω g : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J) (s : Bool) :
    (∑' q : J→ℕ, ENNReal.ofReal
      (‖finiteDrivenHeatOp hΩ ht (physicalSpinForce Ω g s) (U (lp.single 2 q 1))‖^2)) =
      ENNReal.ofReal (∏ j, Real.exp ((t+t)*g j^2/Ω j)*(2*Real.sinh (Ω j*(t+t)/2))⁻¹) := by
  let a : HilbertBasis (J→ℕ) ℝ (FiniteBathSpatial J) := HilbertBasis.ofRepr U.symm
  have ha (q : J→ℕ) : a q=U (lp.single 2 q 1) := by
    refine (a.repr_symm_single q).symm.trans ?_
    change U.symm.symm (lp.single 2 q 1)=_
    rw [LinearIsometryEquiv.symm_symm]
  have hm := physical_kernel_operator_hsMass (finiteDrivenL2Kernel hΩ ht (physicalSpinForce Ω g s)) a
  unfold hsMass at hm
  simp_rw [ha] at hm
  change (∑' (i : J→ℕ), ENNReal.ofReal
    (‖finiteDrivenHeatOp hΩ ht (physicalSpinForce Ω g s) (U (lp.single 2 i 1))‖^2)) = _ at hm
  rw [hm]
  congr 1
  change (∫ x, ∫ y, finiteDrivenKernel Ω (physicalSpinForce Ω g s) t x y^2) = _
  simp_rw [finiteDriven_row_sq hΩ ht]
  rw [finiteDrivenKernel_trace hΩ (add_pos ht ht)]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_div_assoc,physicalSpinForce_shift_energy hΩ,←mul_div_assoc]

variable [DecidableEq J]

/-- True original no-flip Gibbs trace equals the physical oscillator cycle
trace with only the explicit normal-ordering zero point. In the normalized
circle it cancels. -/
theorem original_diagonal_partition_physical {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (g : J→ℝ) :
    (∑' q : SKFock.Index J, Real.exp (-(t+t)*drivenEigenvalue Ω g q)) =
      Real.exp ((t+t)*zeroPoint Ω) *
        (∫ x, spinDiagonalKernel Ω g (t+t) x x ∂spinPhysicalVolume J) := by
  obtain ⟨U,hU⟩ := finiteMode_spatial_unitary hΩ
  let a : HilbertBasis (SKFock.Index J) ℝ (SKFock.Fock J) := originalOccupationBasis
  let b := originalDrivenBasis Ω g
  let M := Real.exp ((t+t)*zeroPoint Ω)
  have hm (s : Bool) (q : J→ℕ) :
      ‖realSpectralHeat b (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g) ht.le (a (s,q))‖^2 =
        M*‖finiteDrivenHeatOp hΩ ht (physicalSpinForce Ω g s) (U (lp.single 2 q 1))‖^2 := by
    change ‖realSpectralHeat b (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g) ht.le
      (originalOccupationBasis (s,q))‖^2 = _
    rw [originalOccupationBasis_at,←occupation_single_place,original_diagonal_heat_at_spin hΩ ht g s U hU,
      norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,originalSpinPlace_norm,U.symm.norm_map,mul_pow,
      pow_two (Real.exp _),←Real.exp_add]
    unfold M
    congr 2
    ring
  have h := realSpectralHeat_basis_mass a b (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g) ht.le
  unfold hsMass at h
  change (∑' (i : Bool×(J→ℕ)), ENNReal.ofReal
    (‖realSpectralHeat b (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g) ht.le (a i)‖^2)) = _ at h
  rw [ENNReal.tsum_prod'] at h
  let P := ∏ j, Real.exp ((t+t)*g j^2/Ω j)*(2*Real.sinh (Ω j*(t+t)/2))⁻¹
  have hM : 0≤M := (Real.exp_pos _).le
  have hP : 0≤P := by
    apply Finset.prod_nonneg
    intro j _
    have hj := hΩ j
    have hs := Real.sinh_pos_iff.mpr (show 0<Ω j*(t+t)/2 by positivity)
    positivity
  simp_rw [hm,ENNReal.ofReal_mul hM,ENNReal.tsum_mul_left,physical_bath_hs_trace hΩ ht U] at h
  have hs : ENNReal.ofReal M*(∑' _ : Bool, ENNReal.ofReal P) = ENNReal.ofReal (M*(2*P)) := by
    rw [←ENNReal.tsum_mul_left,tsum_fintype,Fintype.sum_bool,←two_mul,show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
      ENNReal.ofReal_mul hM,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    ac_rfl
  change ENNReal.ofReal M*(∑' _ : Bool, ENNReal.ofReal P) = _ at h
  rw [hs] at h
  rw [spinDiagonalKernel_trace hΩ (add_pos ht ht)]
  change _ = M*(2*P)
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hr
  have hn : 0≤M*(2*P) := mul_nonneg hM (mul_nonneg (by norm_num : (0:ℝ)≤2) hP)
  rw [ENNReal.toReal_ofReal hn] at hr
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hr.symm

#print axioms original_diagonal_partition_physical
end SK.PhysicalRenewal.Mehl
