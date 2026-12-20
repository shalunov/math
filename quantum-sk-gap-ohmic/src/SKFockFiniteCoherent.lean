module

public import SKFockOneModeCoherent
public import SKProjectedLaplaceTotal
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

def finiteFockAmplitude (z : J → ℝ) (q : J → ℕ) : ℝ := ∏ j, fockAmplitude (z j) (q j)

private theorem occupation_count_pi :
    Measure.pi (fun _ : J => (Measure.count : Measure ℕ)) = (Measure.count : Measure (J→ℕ)) := by
  apply Measure.ext_of_singleton
  intro q
  rw [Measure.pi_singleton]
  simp

private theorem coh_count_gram (z w : ℝ) :
    (∫ n, fockAmplitude z n * fockAmplitude w n ∂(Measure.count : Measure ℕ)) = Real.exp (z*w) := by
  have hp : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]; norm_num
  have hi : Integrable (fun n => fockAmplitude z n * fockAmplitude w n) (Measure.count : Measure ℕ) := by
    apply integrable_count_iff.mpr
    have h := lp.summable_mul hp (fockCoherent z) (fockCoherent w)
    simpa only [norm_mul,fockCoherent_at] using h
  rw [integral_countable hi, ←fockCoherent_inner z w]
  change (∑' n, (Measure.count : Measure ℕ).real {n} •
      (fockAmplitude z n * fockAmplitude w n)) =
    ∑' n, ⟪fockCoherent z n,fockCoherent w n⟫_ℝ
  simp [Measure.real,fockCoherent_at,mul_comm]

private theorem finiteFock_integral_gram (z w : J→ℝ) :
    (∫ q, finiteFockAmplitude z q * finiteFockAmplitude w q ∂(Measure.count : Measure (J→ℕ))) =
      Real.exp (∑ j, z j*w j) := by
  classical
  unfold finiteFockAmplitude
  simp_rw [←Finset.prod_mul_distrib]
  rw [←occupation_count_pi,
    integral_fintype_prod_eq_prod (fun (j : J) (n : ℕ) => fockAmplitude (z j) n * fockAmplitude (w j) n)]
  simp_rw [coh_count_gram]
  rw [Real.exp_sum]

abbrev FiniteBathFock (J : Type*) := lp (fun _ : J→ℕ => ℝ) 2

/-- Genuine finite-mode occupation coherent vectors. The occupation on each
mode runs over all natural numbers; no Hilbert-space truncation is used. -/
def finiteFockCoherent (z : J→ℝ) : FiniteBathFock J :=
  ⟨finiteFockAmplitude z, memℓp_gen (by
    have hi : Integrable (fun q => finiteFockAmplitude z q * finiteFockAmplitude z q)
        (Measure.count : Measure (J→ℕ)) := by
      apply Integrable.of_integral_ne_zero
      rw [finiteFock_integral_gram]
      exact (Real.exp_pos _).ne'
    have h := integrable_count_iff.mp hi
    simpa only [show (2:ℝ≥0∞).toReal=2 by norm_num,Real.rpow_two, norm_mul,pow_two] using h)⟩

theorem finiteFockCoherent_at (z : J→ℝ) (q : J→ℕ) :
    finiteFockCoherent z q = finiteFockAmplitude z q := rfl

theorem finiteFock_gram (z w : J→ℝ) :
    ⟪finiteFockCoherent z,finiteFockCoherent w⟫_ℝ = Real.exp (∑ j,z j*w j) := by
  have hp : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]; norm_num
  have hi : Integrable (fun q => finiteFockAmplitude z q * finiteFockAmplitude w q)
      (Measure.count : Measure (J→ℕ)) := by
    apply integrable_count_iff.mpr
    have h := lp.summable_mul hp (finiteFockCoherent z) (finiteFockCoherent w)
    simpa only [norm_mul,finiteFockCoherent_at] using h
  rw [←finiteFock_integral_gram,integral_countable hi]
  change (∑' q, ⟪finiteFockCoherent z q, finiteFockCoherent w q⟫_ℝ) =
    ∑' q, (Measure.count : Measure (J→ℕ)).real {q} •
      (finiteFockAmplitude z q * finiteFockAmplitude w q)
  simp [Measure.real,finiteFockCoherent_at,mul_comm]

private def castOccupation (q : J→ℕ) : J→ℝ := fun j => q j

private theorem castOccupation_measEmb : MeasurableEmbedding (castOccupation (J:=J)) := by
  refine ⟨fun x y h => ?_, measurable_of_countable _, ?_⟩
  · funext j
    exact Nat.cast_injective (congrFun h j)
  · intro s _
    exact (s.to_countable.image castOccupation).measurableSet

private theorem linear_coords [DecidableEq J] (L : (J→ℝ) →L[ℝ] ℝ) (x : J→ℝ) :
    L x = ∑ j, L (Pi.single j (1:ℝ)) * x j := by
  rw [← L.sum_comp_single]
  apply Finset.sum_congr rfl
  intro j _
  have hu : Pi.single j (x j) = (x j) • Pi.single j (1:ℝ) := by
    ext i
    by_cases hi : i=j
    · subst i; simp
    · simp [Pi.single_eq_of_ne hi]
  change L (Pi.single j (x j)) = _
  rw [hu,map_smul,smul_eq_mul,mul_comm]

private theorem finiteAmp_factor [DecidableEq J] (L : (J→ℝ) →L[ℝ] ℝ) (q : J→ℕ) :
    finiteFockAmplitude 1 q * Real.exp (L (castOccupation q)) =
      finiteFockAmplitude (fun j => Real.exp (L (Pi.single j (1:ℝ)))) q := by
  rw [linear_coords L,Real.exp_sum]
  unfold finiteFockAmplitude
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold fockAmplitude castOccupation
  rw [Pi.one_apply, one_pow, ←Real.exp_nat_mul]
  rw [show (q j : ℝ)*L (Pi.single j (1:ℝ)) = L (Pi.single j (1:ℝ)) * q j by ring]
  ring

/-- Complete actual finite-mode occupation coherent family, with the same
projection/Laplace uniqueness as the spatial finite Gaussian family. -/
theorem finiteFock_total (u : FiniteBathFock J)
    (h : ∀ z : J→ℝ, ⟪u,finiteFockCoherent z⟫_ℝ = 0) : u = 0 := by
  classical
  let m : Measure (J→ℝ) := (Measure.count : Measure (J→ℕ)).map castOccupation
  let hSigma : SigmaFinite m := castOccupation_measEmb.sigmaFinite_map
  let c (q : J→ℕ) := u q * finiteFockAmplitude 1 q
  let f : (J→ℝ) → ℝ := Function.extend castOccupation c 0
  have hfm : Measurable f := castOccupation_measEmb.measurable_extend
    (measurable_of_countable _) measurable_const
  have hfc (q : J→ℕ) : f (castOccupation q) = c q :=
    castOccupation_measEmb.injective.extend_apply _ _ _
  have hpf (L : (J→ℝ) →L[ℝ] ℝ) (q : J→ℕ) :
      f (castOccupation q) * Real.exp (L (castOccupation q)) =
        u q * finiteFockAmplitude (fun j => Real.exp (L (Pi.single j (1:ℝ)))) q := by
    rw [hfc]
    unfold c
    rw [mul_assoc,finiteAmp_factor]
  have hcnt (z : J→ℝ) : Integrable (fun q => u q * finiteFockAmplitude z q)
      (Measure.count : Measure (J→ℕ)) := by
    have hp : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
      rw [Real.holderConjugate_iff]; norm_num
    exact integrable_count_iff.mpr (by
      simpa only [norm_mul,finiteFockCoherent_at] using lp.summable_mul hp u (finiteFockCoherent z))
  have hzCnt (z : J→ℝ) :
      (∫ q, u q * finiteFockAmplitude z q ∂(Measure.count : Measure (J→ℕ))) = 0 := by
    rw [integral_countable (hcnt z)]
    have hh := h z
    change (∑' q, ⟪u q,finiteFockCoherent z q⟫_ℝ) = 0 at hh
    simpa [Measure.real,Real.inner_apply,finiteFockCoherent_at,mul_comm] using hh
  have hm (L : (J→ℝ) →L[ℝ] ℝ) : Measurable (fun x => f x * Real.exp (L x)) :=
    hfm.mul (Real.continuous_exp.comp L.continuous).measurable
  have hI (L : (J→ℝ) →L[ℝ] ℝ) : Integrable (fun x => f x * Real.exp (L x)) m := by
    apply (integrable_map_measure (hm L).aestronglyMeasurable castOccupation_measEmb.measurable.aemeasurable).mpr
    change Integrable (fun q => f (castOccupation q) * Real.exp (L (castOccupation q))) _
    simp_rw [hpf]
    exact hcnt _
  have hZ (L : (J→ℝ) →L[ℝ] ℝ) : (∫ x, f x * Real.exp (L x) ∂m) = 0 := by
    unfold m
    rw [integral_map castOccupation_measEmb.measurable.aemeasurable (hm L).aestronglyMeasurable]
    simp_rw [hpf]
    exact hzCnt _
  have hzero := density_zero_of_all_linear_laplace m hI hZ
  have ha : ∀ᵐ q ∂(Measure.count : Measure (J→ℕ)), f (castOccupation q) = 0 :=
    ((ae_map_iff castOccupation_measEmb.measurable.aemeasurable
      (hfm (MeasurableSet.singleton 0))).mp hzero)
  apply lp.ext
  funext q
  have hq := Measure.ae_count_iff.mp ha q
  rw [hfc] at hq
  have hp : 0 < finiteFockAmplitude 1 q := by
    unfold finiteFockAmplitude
    apply Finset.prod_pos
    intro j _
    unfold fockAmplitude
    simp only [Pi.one_apply,one_pow]
    positivity
  change u q = 0
  exact (mul_eq_zero.mp hq).resolve_right hp.ne'

#print axioms finiteFock_gram
#print axioms finiteFock_total

end SK.PhysicalRenewal.Mehl
