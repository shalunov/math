module

public import QuantumActionVariation
public import QuantumTaylorFromKL
public import QuantumCoercivePoint

@[expose] public section

open MeasureTheory Set Filter InformationTheory
open scoped ENNReal
namespace FiniteOrderHelper.QuantumScore
open FreeQuantum JumpVariance
open Paper3.FreePair.Circle

lemma mismatch_real (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] (β r t : ℝ) :
    (∫ w, QuantumLocal.mismatch β r (w,t) ∂ν) =
      ν.real (QuantumLocal.disagree t (shifted β r t)) := by
  have hi : (fun w => QuantumLocal.mismatch β r (w,t)) =
      (QuantumLocal.disagree t (shifted β r t)).indicator (fun _ => (1:ℝ)) := by
    funext w
    change (if Paper3.value w t ≠ Paper3.value w (shifted β r t) then (1:ℝ) else 0) =
      (QuantumLocal.disagree t (shifted β r t)).indicator (fun _ => (1:ℝ)) w
    by_cases H : w∈QuantumLocal.disagree t (shifted β r t)
    · rw [indicator_of_mem H, if_pos (show Paper3.value w t ≠ Paper3.value w (shifted β r t) from H)]
    · rw [indicator_of_notMem H, if_neg (show ¬ (Paper3.value w t ≠ Paper3.value w (shifted β r t)) from H)]
  rw [hi]
  exact integral_indicator_one (QuantumLocal.disagree_measurable _ _)

/-- Supplies the exact Bernoulli identity and reference slopes to the
uniform Taylor and coercivity estimates; uses real event mass, not a
separate assumed mismatch variable. -/
theorem physical_correlation_controls {β Γ r t : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (hr : r∈Ioc 0 (β/2)) (ht : t∈Icc 0 β)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (hfin : klDiv ν (μ β Γ) ≠ ⊤) :
    let D := (klDiv ν (μ β Γ)).toReal
    let x := QuantumLocal.qcorr β r ν t
    let y := c β Γ r
    |x|≤1 ∧ |y|≤1 ∧
      |x-y|≤(2+4*Real.sqrt (κ β Γ))*(Real.sqrt r*Real.sqrt D+D) ∧
      (16*D<kzero β Γ*r → max |x| |y|≤Real.exp (-(kzero β Γ*r))) := by
  letI := free_prob hβ.le hΓ.le
  let S := QuantumLocal.disagree t (shifted β r t)
  let d := ν.real S
  let u := (μ β Γ).real S
  have hS : MeasurableSet S := QuantumLocal.disagree_measurable _ _
  have hdu : d≤1 := by
    calc _ ≤ ν.real univ := measureReal_mono (subset_univ S)
         _ = _ := probReal_univ
  have hx : QuantumLocal.qcorr β r ν t=1-2*d := by
    rw [QuantumLocal.qcorr,mismatch_real]
  have hy : c β Γ r=1-2*u := by
    rw [←actual_free_corr_shift hΓ.le ⟨hr.1.le,hr.2.trans (by linarith)⟩ ht,
      QuantumLocal.qcorr,mismatch_real]
  have huDef : u=(1-c β Γ r)/2 := by linarith only [hy]
  have hu2 : u≤1/2 := by rw [huDef]; linarith only [(c_pos β Γ r).le]
  have hs := c_mismatch_slopes hβ hΓ (Ioc_subset_Icc_self hr)
  have hupos : 0<u := by rw [huDef]; exact (mul_pos (kzero_pos hβ hΓ) hr.1).trans_le hs.1
  have hKL := QuantumLocal.loop_disagree_KL hβ.le hΓ.le ν t (shifted β r t)
    hfin hupos (show u<1 by linarith)
  have hmL : kzero β Γ*r≤u := by rw [huDef]; exact hs.1
  have hmU : u≤κ β Γ*r := by rw [huDef]; exact hs.2
  dsimp only
  rw [hx,hy]
  simpa only [neg_mul] using QuantumLocal.correlation_controls (d:=d) (u:=u) measureReal_nonneg hdu hupos hu2
    ENNReal.toReal_nonneg hKL (kzero_pos hβ hΓ).le (kappa_pos hβ hΓ).le hr.1.le hmL hmU

/-- Physical first-order action power at a positive shorter-circle distance. -/
theorem physical_first_order_bound {β Γ r t : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (hr : r∈Ioc 0 (β/2)) (ht : t∈Icc 0 β)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (hfin : klDiv ν (μ β Γ) ≠ ⊤) (p : ℕ) (hp : 1≤p) :
    let D := (klDiv ν (μ β Γ)).toReal
    let x := QuantumLocal.qcorr β r ν t
    let y := c β Γ r
    |x^p-y^p| ≤ ((p:ℝ)*Real.exp (-(kzero β Γ*((p-1:ℕ):ℝ)*r)) +
      (if kzero β Γ*r≤16*D then 2/(kzero β Γ*r) else 0))*|x-y| := by
  letI := free_prob hβ.le hΓ.le
  let S := QuantumLocal.disagree t (shifted β r t)
  let d := ν.real S
  let u := (μ β Γ).real S
  have hdu : d≤1 := (measureReal_mono (subset_univ S)).trans probReal_univ.le
  have hx : QuantumLocal.qcorr β r ν t=1-2*d := by rw [QuantumLocal.qcorr,mismatch_real]
  have hy : c β Γ r=1-2*u := by
    rw [←actual_free_corr_shift hΓ.le ⟨hr.1.le,hr.2.trans (by linarith)⟩ ht,
      QuantumLocal.qcorr,mismatch_real]
  have huDef : u=(1-c β Γ r)/2 := by linarith only [hy]
  have hu2 : u≤1/2 := by rw [huDef]; linarith only [(c_pos β Γ r).le]
  have hs := c_mismatch_slopes hβ hΓ (Ioc_subset_Icc_self hr)
  have hupos : 0<u := by rw [huDef]; exact (mul_pos (kzero_pos hβ hΓ) hr.1).trans_le hs.1
  have hKL := QuantumLocal.loop_disagree_KL hβ.le hΓ.le ν t (shifted β r t)
    hfin hupos (show u<1 by linarith)
  have hmL : kzero β Γ*r≤u := by rw [huDef]; exact hs.1
  dsimp only
  rw [hx,hy]
  exact first_order_action_point p hp measureReal_nonneg hdu hupos hu2 (kzero_pos hβ hΓ) hr.1 hmL hKL

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.physical_correlation_controls
#print axioms FiniteOrderHelper.QuantumScore.physical_first_order_bound
