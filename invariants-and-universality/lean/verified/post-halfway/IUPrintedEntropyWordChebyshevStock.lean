module
public import IUPrintedEntropyWordMomentsStock
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

def wordMean {n : ℕ} (f : X → ℝ) (x : Fin n → X) : ℝ := wordSum f x/(n:ℝ)

theorem markovRealIntegral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {g : Y → ℝ} (hg : Measurable g) (hint : Integrable g μ) (h₀ : ∀ x, 0 ≤ g x)
    (s : Set Y) (t : ℝ) (hs : ∀ x ∈ s, t ≤ g x) :
    ENNReal.ofReal t * μ s ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h₀)]
  exact (mul_le_mul' le_rfl (measure_mono fun x hx => ENNReal.ofReal_le_ofReal (hs x hx))).trans
    (mul_meas_ge_le_lintegral hg.ennreal_ofReal _)

omit [MeasurableSpace X] in
theorem wordSum_abs_bound {n : ℕ} {f : X→ℝ} (R : ℝ) (hR : ∀ x, |f x| ≤ R)
    (x : Fin n→X) : |wordSum f x| ≤ (n:ℝ)*R := by
  unfold wordSum
  calc
    _ ≤ ∑ i : Fin n, |f (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, R := Finset.sum_le_sum fun _ _ => hR _
    _ = _ := by simp

omit [MeasurableSpace X] in
theorem wordMean_sub_const {n : ℕ} (hn : 0 < n) (f : X→ℝ) (c : ℝ) (x : Fin n→X) :
    wordMean (fun y => f y-c) x = wordMean f x-c := by
  simp only [wordMean,wordSum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp

theorem wordMean_bad_event_of_centered {f : X→ℝ} (hf : Measurable f)
    (hz : ∫ x, f x ∂π = 0) (R : ℝ) (hR : 0 ≤ R) (hb : ∀ x, |f x| ≤ R)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      fixedWordMeasure π n {x | δ ≤ |wordMean f x|} < ENNReal.ofReal η := by
  let V := ∫ x, (f x)^2 ∂π
  let d := δ^2 * η
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (V/d)
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hn)
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
  let sq : (Fin n→X) → ℝ := fun x => (wordSum f x)^2
  let S : Set (Fin n→X) := {x | δ ≤ |wordMean f x|}
  let t := ((n:ℝ)*δ)^2
  have hsq : Measurable sq := (wordSum_measurable hf).pow_const 2
  have hb_sq : Integrable sq (fixedWordMeasure π n) := by
    apply Integrable.of_bound hsq.aestronglyMeasurable (((n:ℝ)*R)^2)
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,sq,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (wordSum_abs_bound R hb x) _
  have hsq_nn (x : Fin n→X) : 0 ≤ sq x := sq_nonneg _
  have hS (x : Fin n→X) (hx : x∈S) : t ≤ sq x := by
    change δ ≤ |wordSum f x/(n:ℝ)| at hx
    rw [abs_div,abs_of_pos hnR] at hx
    have ht : (n:ℝ)*δ ≤ |wordSum f x| := by
      rw [mul_comm]
      exact (le_div_iff₀ hnR).mp hx
    exact (pow_le_pow_left₀ (by positivity) ht 2).trans_eq (sq_abs _)
  have he := markovRealIntegral (fixedWordMeasure π n) hsq hb_sq hsq_nn S t hS
  change ENNReal.ofReal t * _ ≤ ENNReal.ofReal (∫ x : Fin n→X, (wordSum f x)^2 ∂fixedWordMeasure π n) at he
  rw [wordIntegral_sumSquare_centered π hf hz R hR hb] at he
  have hNv : V/d < (n:ℝ) := hN.trans_le
    (Nat.cast_le.mpr ((le_max_right 1 N).trans hn))
  have hV : V < (n:ℝ)*d := (div_lt_iff₀ hd).mp hNv
  have hlt : (n:ℝ)*V < t*η := by
    calc
      _ < (n:ℝ)*((n:ℝ)*d) := mul_lt_mul_of_pos_left hV hnR
      _ = _ := by dsimp [d,t]; ring
  change fixedWordMeasure π n S < ENNReal.ofReal η
  by_contra! hBad
  have hL := (mul_le_mul' (le_refl (ENNReal.ofReal t)) hBad).trans he
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ t)] at hL
  exact (not_lt_of_ge hL) ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < t*η)).mpr hlt)

theorem wordMean_bad_event_of_bounded {f : X→ℝ} (hf : Measurable f)
    (R : ℝ) (hR : 0 ≤ R) (hb : ∀ x, |f x| ≤ R) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      fixedWordMeasure π n {x | δ ≤ |wordMean f x - ∫ a, f a ∂π|} < ENNReal.ofReal η := by
  let c := ∫ a, f a ∂π
  let g := fun x => f x-c
  have hg : Measurable g := hf.sub measurable_const
  have hi : Integrable f π := Integrable.of_bound hf.aestronglyMeasurable R
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hzero : ∫ a, g a ∂π = 0 := by
    change ∫ a, f a-c ∂π = 0
    rw [integral_sub hi (integrable_const _),integral_const]
    simp [c]
  have hBound (x : X) : |g x| ≤ R+|c| := by
    have h' : |f x-c| ≤ |f x|+|c| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (f x) 0 c
    exact h'.trans (by linarith [hb x])
  filter_upwards [wordMean_bad_event_of_centered π hg hzero (R+|c|) (by positivity) hBound hδ hη,
    eventually_gt_atTop (0:ℕ)] with n hn hn_pos
  simpa only [g,wordMean_sub_const hn_pos,c] using hn

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.wordMean_bad_event_of_bounded
