module

public import SKFockCoupling

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L]

/-- Integer k is the square-norm weight, hence means k/2 powers on vectors. -/
def PowerDomain (k : ℕ) (u : Index L → ℝ) : Prop :=
  Summable (fun q => (number q + 1)^k * (u q)^2)

theorem powerDomain_mono {i j : ℕ} (hij : i ≤ j) {u : Index L → ℝ}
    (hu : PowerDomain j u) : PowerDomain i u := by
  apply hu.of_nonneg_of_le (fun q => by have := number_nonneg q; positivity)
  intro q
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by have := number_nonneg q; linarith) hij)
    (sq_nonneg _)

theorem powerDomain_add {k : ℕ} {u v : Index L → ℝ}
    (hu : PowerDomain k u) (hv : PowerDomain k v) : PowerDomain k (fun q => u q + v q) := by
  apply ((hu.add hv).mul_left 2).of_nonneg_of_le (fun q => by have := number_nonneg q; positivity)
  intro q
  have hn : 0 ≤ (number q + 1)^k := by have := number_nonneg q; positivity
  have h : (u q + v q)^2 ≤ 2 * ((u q)^2 + (v q)^2) := by nlinarith [sq_nonneg (u q - v q)]
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem powerDomain_smul {k : ℕ} {u : Index L → ℝ}
    (hu : PowerDomain k u) (c : ℝ) : PowerDomain k (fun q => c * u q) := by
  exact (hu.mul_left (c^2)).congr (fun _ => by ring)

theorem powerDomain_flip {k : ℕ} {u : Index L → ℝ}
    (hu : PowerDomain k u) : PowerDomain k (fun q => u (flipEquiv q)) := by
  have hh : Summable ((fun q => (number q + 1)^k * (u q)^2) ∘ (flipEquiv : Index L → Index L)) :=
    hu.comp_injective flipEquiv.injective
  change PowerDomain k (fun q => u (flipEquiv q))
  exact hh

theorem powerDomain_sign {k : ℕ} {u : Index L → ℝ}
    (hu : PowerDomain k u) : PowerDomain k (fun q => spinSign q * u q) := by
  exact hu.congr (fun q => by
    have h : spinSign q ^ 2 = 1 := by rw [← sq_abs, spinSign_abs]; norm_num
    rw [mul_pow, h, one_mul])

theorem powerDomain_sum {I : Type*} (s : Finset I) {k : ℕ} (u : I → Index L → ℝ)
    (h : ∀ i ∈ s, PowerDomain k (u i)) : PowerDomain k (fun q => ∑ i ∈ s, u i q) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact summable_zero.congr (fun _ => by simp)
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact powerDomain_add (h _ (Finset.mem_insert_self i s))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

variable [DecidableEq L]

theorem powerDomain_raise {k : ℕ} {u : Index L → ℝ} (j : L)
    (h : PowerDomain (k+1) u) : PowerDomain k (raise j u) := by
  apply (successor_summable_iff j _ (fun q hq => by simp [raise, hq])).mp
  apply (h.mul_left ((2 : ℝ)^k)).of_nonneg_of_le (fun q => by have := number_nonneg (up j q); positivity)
  intro q
  have hn := number_nonneg q
  have hw : (number (up j q) + 1)^k ≤ (2 * (number q + 1))^k := by
    apply pow_le_pow_left₀
    · have := number_nonneg (up j q)
      linarith
    · rw [number_up]
      linarith
  have hj : (q.2 j : ℝ) + 1 ≤ number q + 1 := by linarith [occupation_le_number q j]
  simp only [raise_at_up, mul_pow (Real.sqrt _) (u q), Real.sq_sqrt (by positivity : 0 ≤ (q.2 j : ℝ)+1)]
  calc
    _ ≤ ((2 * (number q + 1))^k * (number q + 1)) * (u q)^2 := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hw hj (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; ring

theorem powerDomain_lower {k : ℕ} {u : Index L → ℝ} (j : L)
    (h : PowerDomain (k+1) u) : PowerDomain k (lower j u) := by
  apply (h.comp_injective (up_injective j)).of_nonneg_of_le
    (fun q => by have := number_nonneg q; positivity)
  intro q
  have ht := number_nonneg q
  have hj : (q.2 j : ℝ) + 1 ≤ number (up j q) + 1 := by
    rw [number_up]
    linarith [occupation_le_number q j]
  have hw : (number q + 1)^k ≤ (number (up j q) + 1)^k := by
    apply pow_le_pow_left₀ (by positivity)
    simp [number_up]
  simp only [Function.comp_apply, lower, mul_pow (Real.sqrt _) (u (up j q)),
    Real.sq_sqrt (by positivity : 0 ≤ (q.2 j : ℝ)+1), pow_succ _ k]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hw hj (by positivity) (by have := number_nonneg (up j q); positivity))
    (sq_nonneg _)

omit [DecidableEq L] in
theorem powerDomain_from_energy {k : ℕ} {u : Index L → ℝ} (Ω : L → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hΩ : ∀ j, δ ≤ Ω j)
    (h : PowerDomain k (fun q => (energy Ω q + δ) * u q)) :
    PowerDomain (k+2) u := by
  apply (h.mul_left (δ⁻¹ ^ 2)).of_nonneg_of_le (fun q => by have := number_nonneg q; positivity)
  intro q
  have hn := number_nonneg q
  have he := number_mul_le_energy Ω δ hΩ q
  have hE : 0 ≤ energy Ω q + δ := by
    have := energy_nonneg Ω (fun j => hδ.le.trans (hΩ j)) q
    positivity
  have hh : number q + 1 ≤ δ⁻¹ * (energy Ω q + δ) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hδ]
    linarith
  have hred := (sq_le_sq₀ (by positivity : 0 ≤ number q + 1)
    (by positivity : 0 ≤ δ⁻¹ * (energy Ω q + δ))).2 hh
  calc
    _ = (number q + 1)^2 * ((number q + 1)^k * (u q)^2) := by rw [pow_add]; ring
    _ ≤ (δ⁻¹ * (energy Ω q + δ))^2 * ((number q + 1)^k * (u q)^2) :=
      mul_le_mul_of_nonneg_right hred (by positivity)
    _ = _ := by ring

end SKFock

#print axioms SKFock.powerDomain_raise
#print axioms SKFock.powerDomain_lower
#print axioms SKFock.powerDomain_from_energy
