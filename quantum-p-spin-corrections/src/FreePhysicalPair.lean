module

public import Paper3.Occupation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal Interval Classical
namespace Paper3.FreePair

def pm (b : Bool) : ℝ := if b then 1 else -1
def pair (w : Loop) (z : ℝ × ℝ) := pm (value w z.1)*pm (value w z.2)
theorem pair_meas : Measurable (fun z : Loop × (ℝ × ℝ) => pair z.1 z.2) := by
  have hp := measurable_of_countable pm
  exact (hp.comp (measurable_value.comp (f := fun z : Loop × ℝ × ℝ => (z.1, z.2.1))
    (measurable_fst.prodMk measurable_snd.fst))).mul
    (hp.comp (measurable_value.comp (f := fun z : Loop × ℝ × ℝ => (z.1, z.2.2))
      (measurable_fst.prodMk measurable_snd.snd)))
theorem pair_abs (w : Loop) (z : ℝ × ℝ) : |pair w z| = 1 := by
  have h (b : Bool) : |pm b| = 1 := by cases b <;> norm_num [pm]
  rw [pair,abs_mul,h,h,one_mul]

def tick (s t x : ℝ) : ℝ := if x ∈ Ioc s t then -1 else 1
def count {m : ℕ} (u : Fin m → ℝ) (t : ℝ) : ℕ :=
  ∑ i, if u i ≤ t then 1 else 0

theorem tick_product {m : ℕ} (u : Fin m → ℝ) {s t : ℝ} (hst : s ≤ t) :
    (-1:ℝ)^count u s * (-1)^count u t = ∏ i, tick s t (u i) := by
  rw [count, count, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h₁ : u i ≤ s
  · have h₂ := h₁.trans hst
    simp [tick,h₁,h₂,not_lt.mpr h₁]
  · by_cases h₂ : u i ≤ t
    · simp [tick,h₁,h₂,lt_of_not_ge h₁]
    · simp [tick,h₁,h₂]

theorem value_encode_pm (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) (t : ℝ) :
    pm (value (encode k b u) t) = pm b * (-1)^count u t := by
  let f : ℕ → ℕ := fun j => if (encode k b u).2.2 j ≤ t then 1 else 0
  have he : (∑ j ∈ range (2*k), if (encode k b u).2.2 j ≤ t then 1 else 0 : ℕ) =
      count u t := by
    change (∑ j ∈ range (2*k), f j) = _
    rw [← Fin.sum_univ_eq_sum_range f]
    apply Finset.sum_congr rfl
    intro j _
    simp [f,encode,j.isLt]
  unfold value
  change pm (xor b (decide ((∑ j ∈ range (2*k), if (encode k b u).2.2 j ≤ t then 1 else 0 : ℕ) % 2 = 1))) = _
  rw [he, neg_one_pow_eq_ite]
  have h := Nat.mod_two_eq_zero_or_one (count u t)
  rcases h with h|h
  · have heven : Even (count u t) := Nat.even_iff.mpr h
    cases b <;> norm_num [h,heven,pm]
  · have hn : ¬ Even (count u t) := by rw [Nat.even_iff,h]; omega
    cases b <;> norm_num [h,hn,pm]

theorem pair_encode (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) {s t : ℝ} (hst : s ≤ t) :
    pair (encode k b u) (s,t) = ∏ i, tick s t (u i) := by
  unfold pair
  simp only [value_encode_pm]
  rw [← tick_product u hst]
  have hb : pm b * pm b = 1 := by cases b <;> norm_num [pm]
  calc _ = (pm b * pm b) * ((-1)^count u s * (-1)^count u t) := by ring
       _ = _ := by rw [hb,one_mul]

theorem tick_integral {L s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    (∫ x in Icc (0:ℝ) L, tick s t x) = L - 2*(t-s) := by
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) L)
  have hL : 0 ≤ L := hs.trans (hst.trans ht)
  have hsub : Ioc s t ⊆ Icc 0 L := fun x hx => ⟨hs.trans hx.1.le,hx.2.trans ht⟩
  have hm : μ.real (Ioc s t) = t-s := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
  let f : ℝ → ℝ := (Ioc s t).indicator (fun _ => (1:ℝ))
  have hf : Integrable f μ := (integrable_const (1:ℝ)).indicator measurableSet_Ioc
  have hh : ∀ x, tick s t x = 1 - 2 * f x := by
    intro x
    by_cases hx : x ∈ Ioc s t <;> norm_num [tick,f,hx]
  change (∫ x, tick s t x ∂μ) = _
  simp_rw [hh]
  rw [integral_sub (integrable_const _) (hf.const_mul _), integral_const_mul]
  dsimp only [f]
  rw [integral_indicator measurableSet_Ioc]
  have htot : μ.real univ = L := by
    simp [μ,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal hL]
  have hr : (μ.restrict (Ioc s t)).real univ = μ.real (Ioc s t) := by
    simp [measureReal_def, Measure.restrict_apply_univ]
  simp only [integral_const,smul_eq_mul,mul_one,htot,hr,hm]

theorem cube_pair (k : ℕ) (b : Bool) {L s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    (∫ u, pair (encode k b u) (s,t) ∂cube L k) = (L-2*(t-s))^(2*k) := by
  simp_rw [pair_encode k b _ hst]
  unfold cube
  rw [integral_fintype_prod_eq_pow, tick_integral hs hst ht, Fintype.card_fin]

theorem pair_bounded_integ (μ : Measure Loop) [IsFiniteMeasure μ] (s t : ℝ) :
    Integrable (fun w => pair w (s,t)) μ := by
  apply Integrable.of_bound ((pair_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) 1
  apply ae_of_all
  intro w
  change ‖pair w (s,t)‖ ≤ 1
  rw [Real.norm_eq_abs,pair_abs]

theorem bare_pair_ordered {L Γ s t : ℝ} (hΓ : 0 ≤ Γ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    (∫ w, pair w (s,t) ∂bare L Γ) = Real.cosh (Γ * (L-2*(t-s))) := by
  let f : Loop → ℝ := fun w => pair w (s,t)
  have hL : 0 ≤ L := hs.trans (hst.trans ht)
  have hfin : IsFiniteMeasure (bare L Γ) := ⟨by rw [bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hf : Integrable f (bare L Γ) := pair_bounded_integ _ _ _
  change (∫ w, f w ∂bare L Γ) = _
  unfold bare at hf ⊢
  rw [integral_sum_measure hf, ← (even_exp _).tsum_eq]
  apply tsum_congr
  intro k
  have hI (b : Bool) : Integrable f ((cube L k).map (encode k b)) := by
    have hc : IsFiniteMeasure (cube L k) := ⟨by rw [cube_mass hL]; exact ENNReal.ofReal_lt_top⟩
    letI := (cube L k).isFiniteMeasure_map (encode k b)
    exact pair_bounded_integ _ _ _
  have hm (b : Bool) : (∫ w, f w ∂(cube L k).map (encode k b)) = (L-2*(t-s))^(2*k) := by
    rw [integral_map (encode_meas _ _).aemeasurable (hI b).aestronglyMeasurable]
    exact cube_pair _ _ hs hst ht
  rw [integral_smul_measure, integral_add_measure (hI false) (hI true),
    hm,hm,ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_pow]
  ring

def normalized (L Γ : ℝ) : Measure Loop := ENNReal.ofReal ((Real.cosh (L*Γ))⁻¹) • bare L Γ

theorem normalized_probability {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    IsProbabilityMeasure (normalized L Γ) := by
  constructor
  rw [normalized,Measure.smul_apply,bare_mass hL hΓ,smul_eq_mul,← ENNReal.ofReal_mul (by positivity)]
  simp [inv_mul_cancel₀ (Real.cosh_pos (L*Γ)).ne']

def corr (L Γ : ℝ) (r : ℝ) : ℝ := Real.cosh (Γ*(L-2*r)) / Real.cosh (L*Γ)

theorem actual_normalized_pair {L Γ s t : ℝ} (hΓ : 0 ≤ Γ)
    (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    (∫ w, pair w (s,t) ∂normalized L Γ) = corr L Γ |t-s| := by
  unfold normalized corr
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← div_eq_inv_mul]
  by_cases h : s ≤ t
  · rw [abs_of_nonneg (sub_nonneg.mpr h),bare_pair_ordered hΓ hs.1 h ht.2]
  · have h' : t ≤ s := le_of_not_ge h
    rw [abs_of_nonpos (sub_nonpos.mpr h'),neg_sub, ← bare_pair_ordered hΓ ht.1 h' hs.2]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun w => mul_comm ..)

end Paper3.FreePair
#print axioms Paper3.FreePair.actual_normalized_pair

