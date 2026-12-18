module

public import FrozenKeptProfiles
public import FrozenShortCoefficient

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal Classical Topology

namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper

def warmFrac (L : ℝ) (p : ℕ) (θ : ℝ) (ν : Measure Paper3.Loop) : ℝ :=
  actualFractional ν (clockMeasure L) 0 (alignedSign L) p θ

theorem sum_split_clock {L : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (hBL : B⊆Icc 0 L) :
    volume.restrict B + volume.restrict (Icc (0:ℝ) L \ B) = clockMeasure L := by
  have hd : Disjoint B (Icc (0:ℝ) L \ B) := disjoint_compl_right.mono_right (sdiff_subset_compl _ _)
  rw [← Measure.restrict_union hd (measurableSet_Icc.diff hB)]
  have he : B ∪ (Icc (0:ℝ) L \ B) = Icc 0 L := by
    ext x
    constructor
    · rintro (hx|hx)
      · exact hBL hx
      · exact hx.1
    · intro hx
      by_cases hb : x ∈ B
      · exact Or.inl hb
      · exact Or.inr ⟨hx,hb⟩
  rw [he]
  rfl

def warmCharge (L θ τ : ℝ) := θ*L*(1-Real.exp (-2*τ))/4

def keptMean (L : ℝ) (p : ℕ) (τ : ℝ) (ν : Measure Paper3.Loop) :=
  ∫ w, minorOcc L (Icc 0 L\deleteClock L p τ ν) w ∂ν

def frozenScore (L Γ : ℝ) (p : ℕ) (θ : ℝ) (ν : Measure Paper3.Loop) (density : Paper3.Loop → ℝ) :=
  warmFrac L p θ ν - θ*L^2/4 - logEntropy (Paper3.bare L Γ) density

theorem exact_lambda_loss {L θ τ lam : ℝ} (hL : 0<L) (hθ : 0<θ) (hθ' : θ≤1)
    (ht : 0≤τ) {p : ℕ} (hp : 0<p) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (hα : actProb ν≤1/2)
    (hw : volume.real (deleteClock L p τ ν)≤θ*L/2)
    (hw' : 0≤θ*L-2*volume.real (deleteClock L p τ ν))
    (hcoef : lam≤(θ*L-2*volume.real (deleteClock L p τ ν))*(1-4*τ)-(p:ℝ)*keptMean L p τ ν) :
    let B := deleteClock L p τ ν
    let C := Icc 0 L \ B
    (p:ℝ)*(∫ w, minorOcc L C w*(lam-minorOcc L C w) ∂ν) +
      warmCharge L θ τ * volume.real B ≤ θ*L^2/4-warmFrac L p θ ν := by
  let B := deleteClock L p τ ν
  let C := Icc (0:ℝ) L \ B
  let V := volume.restrict B
  let W := volume.restrict C
  let w := volume.real B
  let I := iid ν p
  let Hb := totalMinus V (alignedSign L) p
  let Hc := totalMinus W (alignedSign L) p
  let m := keptMean L p τ ν
  let M := ∫ w, (minorOcc L C w)^2 ∂ν
  have hB := deleteClock_meas L p τ ν
  have hBI : B⊆Icc 0 L := inter_subset_left
  have hCI : C⊆Icc 0 L := sdiff_subset
  have hV : IsFiniteMeasure V :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hBI).trans_lt measure_Icc_lt_top))
  have hW : IsFiniteMeasure W :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hCI).trans_lt measure_Icc_lt_top))
  have hsplit : V+W = clockMeasure L := sum_split_clock hB hBI
  have hsumL : (V+W).real univ=L := by rw [hsplit,clock_length hL.le]
  have hwV : V.real univ=w := by simp [V,w,measureReal_def]
  have hbase : actualFractional ν V W (alignedSign L) p θ = warmFrac L p θ ν := by
    unfold warmFrac actualFractional
    rw [hsplit,add_zero]
  have hf := actual_fractional_deficit ν V W (alignedSign L) p hθ' (aligned_meas L) (aligned_abs L)
  dsimp only at hf
  rw [hsumL,hwV,hbase] at hf
  change (θ*L-2*w)*(∫ r,Hc r ∂I)-(∫ r,(Hc r)^2 ∂I)+(θ*L-w)*(∫ r,Hb r ∂I)≤_ at hf
  have hhc : (1-4*τ)*(p:ℝ)*m ≤ ∫ r,Hc r ∂I := first_kept_lower hL ht hp ν hα
  have hsq : (∫ r,(Hc r)^2 ∂I) ≤ p*M+(p*m)^2 := product_occupation_second hL.le hCI ν p
  have hhb : (1-Real.exp (-2*τ))*w/2 ≤ ∫ r,Hb r ∂I := first_deleted_lower hL hp ν hα
  have hbn : 0≤∫ r,Hb r ∂I :=
    integral_nonneg (fun r => (totalMinus_range V _ p (aligned_meas L) (aligned_abs L) r).1)
  have hbcoef : θ*L/2 ≤ θ*L-w := by dsimp [w]; linarith
  have hBcost : warmCharge L θ τ*w ≤ (θ*L-w)*(∫ r,Hb r ∂I) := by
    have hnon : 0≤θ*L/2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hhb hnon
    have h2 := mul_le_mul_of_nonneg_right hbcoef hbn
    unfold warmCharge
    nlinarith
  have hm : 0≤(p:ℝ)*m := mul_nonneg (Nat.cast_nonneg p)
    (integral_nonneg (fun z => (minorOcc_half hL.le hCI z).1))
  have h1 := mul_le_mul_of_nonneg_left hhc (show 0≤θ*L-2*w from hw')
  have h2 := mul_le_mul_of_nonneg_right hcoef hm
  change lam≤(θ*L-2*w)*(1-4*τ)-(p:ℝ)*m at hcoef
  change lam*((p:ℝ)*m)≤((θ*L-2*w)*(1-4*τ)-(p:ℝ)*m)*((p:ℝ)*m) at h2
  have hlin : p*(lam*m-M)+warmCharge L θ τ*w ≤ θ*L^2/4-warmFrac L p θ ν :=
    by nlinarith only [hf,h1,h2,hsq,hBcost]
  have hi : Integrable (minorOcc L C) ν := by
    refine Integrable.of_bound (minorOcc_meas L C).aestronglyMeasurable (L/2) ?_
    exact ae_of_all _ (fun z => by
      obtain ⟨ha,hb⟩ := minorOcc_half hL.le hCI z
      rwa [Real.norm_eq_abs,abs_of_nonneg ha])
  have hi2 : Integrable (fun z => (minorOcc L C z)^2) ν := by
    refine Integrable.of_bound ((minorOcc_meas L C).pow_const 2).aestronglyMeasurable ((L/2)^2) ?_
    exact ae_of_all _ (fun z => by
      change ‖(minorOcc L C z)^2‖≤_
      obtain ⟨ha,hb⟩ := minorOcc_half hL.le hCI z
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ ha hb _)
  have he (z : Paper3.Loop) : minorOcc L C z*(lam-minorOcc L C z) =
      lam*minorOcc L C z-(minorOcc L C z)^2 := by ring
  change p*(∫ z, minorOcc L C z*(lam-minorOcc L C z) ∂ν)+warmCharge L θ τ*w≤_
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) hi2,integral_const_mul]
  exact hlin

theorem warmCharge_pos {L θ τ : ℝ} (hL : 0<L) (hθ : 0<θ) (hτ : 0<τ) :
    0<warmCharge L θ τ := by
  have hh : 0<1-Real.exp (-2*τ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold warmCharge
  positivity

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.exact_lambda_loss
