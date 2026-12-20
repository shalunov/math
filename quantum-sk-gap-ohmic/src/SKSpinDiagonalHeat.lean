module

public import SKFiniteDrivenFockMehler
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

def spinPhysicalVolume (J : Type*) [Fintype J] : Measure (Bool×(J→ℝ)) :=
  (Measure.count : Measure Bool).prod volume

def physicalSpinSign (s : Bool) : ℝ := if s then -1 else 1

/-- Literal original coupling g(b+b†), re-expressed as the physical
coordinate force parameter for a fixed spin, with -f Q in the generator. -/
def physicalSpinForce (Ω g : J→ℝ) (s : Bool) (j : J) : ℝ :=
  -physicalSpinSign s * g j * Real.sqrt (2*Ω j)

def spinHeatDelta (s r : Bool) : ℝ := if r=s then 1 else 0

def spinDiagonalKernel (Ω g : J→ℝ) (t : ℝ) (x y : Bool×(J→ℝ)) : ℝ :=
  spinHeatDelta x.1 y.1 * finiteDrivenKernel Ω (physicalSpinForce Ω g x.1) t x.2 y.2

private theorem spinHeatDelta_count (s : Bool) :
    (∫ r, spinHeatDelta s r ∂(Measure.count : Measure Bool)) = 1 := by
  cases s <;> simp [spinHeatDelta]

private theorem finiteDrivenKernel_ct (Ω f : J→ℝ) (t : ℝ) :
    Continuous (fun q : (J→ℝ)×(J→ℝ) => finiteDrivenKernel Ω f t q.1 q.2) := by
  unfold finiteDrivenKernel
  apply continuous_finsetProd
  intro j _
  unfold drivenKernel kernel exponent
  fun_prop

theorem spinDiagonalKernel_measurable (Ω g : J→ℝ) (t : ℝ) :
    Measurable (fun q : (Bool×(J→ℝ))×(Bool×(J→ℝ)) => spinDiagonalKernel Ω g t q.1 q.2) := by
  let k (p : (Bool×Bool)×((J→ℝ)×(J→ℝ))) : ℝ :=
    spinHeatDelta p.1.1 p.1.2 * finiteDrivenKernel Ω (physicalSpinForce Ω g p.1.1) t p.2.1 p.2.2
  have h : Measurable k := by
    apply measurable_from_prod_countable_right
    intro p
    exact ((finiteDrivenKernel_ct Ω (physicalSpinForce Ω g p.1) t).const_mul
      (spinHeatDelta p.1 p.2)).measurable
  have hr : Measurable (fun q : (Bool×(J→ℝ))×(Bool×(J→ℝ)) => ((q.1.1,q.2.1),(q.1.2,q.2.2))) := by
    fun_prop
  exact h.comp hr

/-- Exact physical spin-diagonal row norm, uniformly before a flip series:
the spin factor is counting measure and not normalized probability. -/
theorem spinDiagonalKernel_row_sq {Ω g : J→ℝ} {t : ℝ}
    (hΩ : ∀j,0<Ω j) (ht : 0<t) (x : Bool×(J→ℝ)) :
    (∫ y, spinDiagonalKernel Ω g t x y ^ 2 ∂spinPhysicalVolume J) =
      spinDiagonalKernel Ω g (t+t) x x := by
  unfold spinDiagonalKernel spinPhysicalVolume
  simp_rw [mul_pow]
  have hp (s r : Bool) : spinHeatDelta s r ^ 2 = spinHeatDelta s r := by
    unfold spinHeatDelta
    split <;> norm_num
  simp_rw [hp]
  rw [integral_prod_mul (spinHeatDelta x.1)
    (fun y => finiteDrivenKernel Ω (physicalSpinForce Ω g x.1) t x.2 y ^ 2),
    spinHeatDelta_count,one_mul,finiteDriven_row_sq hΩ ht]
  simp [spinHeatDelta]

private theorem spinDiagonalKernel_pos_diag {Ω g : J→ℝ} {t : ℝ}
    (hΩ : ∀j,0<Ω j) (ht : 0<t) (x : Bool×(J→ℝ)) :
    0<spinDiagonalKernel Ω g t x x := by
  unfold spinDiagonalKernel finiteDrivenKernel
  rw [show spinHeatDelta x.1 x.1 = 1 by simp [spinHeatDelta],one_mul]
  apply Finset.prod_pos
  intro j _
  unfold drivenKernel
  exact mul_pos (Real.exp_pos _) (kernel_pos (hΩ j) ht _ _)

/-- True trace of the fixed-spin driven bath blocks; the factor 2 comes from
the actual two original spin states. -/
theorem spinDiagonalKernel_trace {Ω g : J→ℝ} {t : ℝ}
    (hΩ : ∀j,0<Ω j) (ht : 0<t) :
    (∫ x, spinDiagonalKernel Ω g t x x ∂spinPhysicalVolume J) =
      2 * ∏ j, Real.exp (t*(g j)^2/(Ω j)) * (2*Real.sinh (Ω j*t/2))⁻¹ := by
  have hf (s : Bool) (j : J) :
      t*(physicalSpinForce Ω g s j)^2/(2*(Ω j)^2) = t*(g j)^2/Ω j := by
    have ho := hΩ j
    unfold physicalSpinForce
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    have hS : (-physicalSpinSign s)^2 = 1 := by
      cases s <;> norm_num [physicalSpinSign]
    rw [hS]
    field_simp [ho.ne']
  have hdiag (x : Bool×(J→ℝ)) :
      spinDiagonalKernel Ω g t x x = finiteDrivenKernel Ω (physicalSpinForce Ω g x.1) t x.2 x.2 := by
    unfold spinDiagonalKernel
    simp [spinHeatDelta]
  have hI (s : Bool) : Integrable (fun x : J→ℝ =>
      finiteDrivenKernel Ω (physicalSpinForce Ω g s) t x x) := by
    apply Integrable.of_integral_ne_zero
    rw [finiteDrivenKernel_trace hΩ ht]
    apply (Finset.prod_pos ?_).ne'
    intro j _
    have hs := Real.sinh_pos_iff.mpr (show 0<Ω j*t/2 by have := hΩ j; positivity)
    positivity
  have hM : AEStronglyMeasurable (fun x => spinDiagonalKernel Ω g t x x) (spinPhysicalVolume J) :=
    ((spinDiagonalKernel_measurable Ω g t).comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
  have hJ : Integrable (fun x => spinDiagonalKernel Ω g t x x) (spinPhysicalVolume J) := by
    unfold spinPhysicalVolume
    rw [integrable_prod_iff hM]
    refine ⟨Measure.ae_count_iff.mpr ?_,?_⟩
    · intro s
      simp_rw [hdiag]
      exact hI s
    · exact Integrable.of_finite
  unfold spinPhysicalVolume
  change Integrable (fun x => spinDiagonalKernel Ω g t x x)
    ((Measure.count : Measure Bool).prod volume) at hJ
  rw [integral_prod _ hJ,integral_count]
  simp_rw [hdiag,finiteDrivenKernel_trace hΩ ht,hf,Finset.sum_const,nsmul_eq_mul]
  norm_num

def spinDiagonalL2Kernel {Ω g : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t) :
    PhysicalL2Kernel (spinPhysicalVolume J) where
  K := spinDiagonalKernel Ω g t
  jointly := (spinDiagonalKernel_measurable Ω g t).aestronglyMeasurable
  row := by
    intro x
    have hm : AEStronglyMeasurable (spinDiagonalKernel Ω g t x) (spinPhysicalVolume J) :=
      ((spinDiagonalKernel_measurable Ω g t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).mpr
    apply Integrable.of_integral_ne_zero
    rw [spinDiagonalKernel_row_sq hΩ ht]
    exact (spinDiagonalKernel_pos_diag hΩ (add_pos ht ht) x).ne'
  diag := by
    simp_rw [spinDiagonalKernel_row_sq hΩ ht]
    apply Integrable.of_integral_ne_zero
    rw [spinDiagonalKernel_trace hΩ (add_pos ht ht)]
    have hp : 0<∏ j, Real.exp ((t+t)*(g j)^2/(Ω j))*(2*Real.sinh (Ω j*(t+t)/2))⁻¹ := by
      apply Finset.prod_pos
      intro j _
      have ho := hΩ j
      have hs := Real.sinh_pos_iff.mpr (show 0<Ω j*(t+t)/2 by positivity)
      positivity
    positivity

#print axioms spinDiagonalKernel_trace
#print axioms spinDiagonalKernel_row_sq

end SK.PhysicalRenewal.Mehl
