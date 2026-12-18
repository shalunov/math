module

public import Paper3.SparseOrder
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {k : ℕ} {D : ℝ} {g : (n : ℕ) → Ω → Couplings n p}

theorem bc (E : ℕ → Set Ω) {b : ℝ} (hb : b < 0)
    (he : ∀ᶠ n : ℕ in atTop, μ.real (E n) ≤ Real.exp (n*b)) :
    ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop, z ∉ E n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let A (n : ℕ) := if N ≤ n then E n else ∅
  have hu (n : ℕ) : μ (A n) ≤ ENNReal.ofReal (Real.exp b ^ n) := by
    unfold A
    split
    next hn =>
      rw [← ofReal_measureReal (μ:=μ) (s:=E n),← Real.exp_nat_mul]
      exact ENNReal.ofReal_le_ofReal (hN n hn)
    simp
  have hs : (∑' n, μ (A n)) ≠ ⊤ := by
    apply ne_of_lt
    apply (ENNReal.tsum_le_tsum hu).trans_lt
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => pow_nonneg (Real.exp_pos _).le i)
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hb))]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hs] with z hz
  filter_upwards [hz,eventually_ge_atTop N] with n h hn
  simpa only [A,if_pos hn] using h

theorem Valid.tail (h : Valid t k D p) (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) :
    ∀ᶠ n : ℕ in atTop, μ.real {z | ¬narrow (high (g n z) t) (k*spacing D n p)} ≤
      Real.exp (n*exponent k D t ((k*spacing D n p+1:ℕ)/(n:ℝ))) := by
  filter_upwards [eventually_gt_atTop 0,h.width,spacing_lower h.scale h.order] with n hn hu hl
  exact finite_tail (hg n) h.threshold.le hn hl.1 hu.le hl.2

theorem Valid.ae (h : Valid t k D p) (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) :
    ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop, narrow (high (g n z) t) (k*spacing D n p) := by
  obtain ⟨b,hb,hb'⟩ := exists_between h.negative
  have hh : ∀ᶠ n : ℕ in atTop, μ.real {z | ¬narrow (high (g n z) t) (k*spacing D n p)} ≤
      Real.exp (n*b) := by
    filter_upwards [h.tail hg,h.rate.eventually_lt_const hb] with n hu he
    exact hu.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg _)))
  simpa only [Set.mem_ofPred_eq,not_not] using
    bc (μ:=μ) (fun n => {z | ¬narrow (high (g n z) t) (k*spacing D n p)}) hb' hh

theorem Valid.radius (h : Valid t k D p) :
    Tendsto (fun n : ℕ => ((k*spacing D n p:ℕ):ℝ)/n) atTop (𝓝 (k*D/p)) := by
  simpa only [Nat.cast_mul,mul_div_assoc] using (spacing_limit h.scale h.order).const_mul (k:ℝ)
end Paper3.Cut
