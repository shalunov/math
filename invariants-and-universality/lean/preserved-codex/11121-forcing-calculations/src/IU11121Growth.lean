import IU11121Creature

/-! Integer interpretation of the large growth and arity comparisons.
All arithmetic here is on ordinary natural numbers and real numbers. -/
namespace IU11121.Measured
noncomputable section

theorem log_compare (c δ : ℕ) :
    ((c : ℝ) / Real.logb 2 (1 + ((2 : ℝ)^c)⁻¹) < δ) ↔
      2^c * (2^c)^δ < (2^c + 1)^δ := by
  have w : 0 < (2 : ℝ)^c := by positivity
  have more : 1 < 1 + ((2 : ℝ)^c)⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr w)
  have m := Real.logb_pos (by norm_num : (1 : ℝ) < 2) more
  rw [div_lt_iff₀ m,← Real.logb_pow,← Nat.cast_lt (α := ℝ) (m := 2^c * (2^c)^δ)]
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [← lt_div_iff₀ (pow_pos w δ),← div_pow,add_div,div_self w.ne',one_div]
  have cmp := Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
    w (pow_pos (zero_lt_one.trans more) δ)
  rw [Real.logb_pow 2 2,Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),mul_one] at cmp
  exact cmp

def multiplier (k : ℕ) := 2^(2^(k+3)) + 1
def exponent (k : ℕ) := 2^(2*k+7)

def IntegerGrowth (k i v : ℕ) : Prop :=
  ∃ δ, v = multiplier k * i + δ ∧
    2^(exponent k) * (2^(exponent k))^δ < (2^(exponent k) + 1)^δ

theorem integer_growth_iff (k i v : ℕ) : IntegerGrowth k i v ↔ threshold k i < (v : ℝ) := by
  have eq : threshold k i = ((multiplier k * i : ℕ) : ℝ) +
      (exponent k : ℝ) / Real.logb 2 (1 + ((2 : ℝ)^(exponent k))⁻¹) := by
    simp only [threshold,multiplier,exponent,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      Nat.cast_pow]
  rw [eq]
  constructor
  · rintro ⟨δ,rfl,h⟩
    rw [Nat.cast_add]
    exact add_lt_add_right ((log_compare _ _).mpr h) _
  · intro h
    have m : 0 < Real.logb 2 (1 + ((2 : ℝ)^(exponent k))⁻¹) := by
      exact Real.logb_pos (by norm_num) (lt_add_of_pos_right _ (by positivity))
    have bound : multiplier k * i < v :=
      (Nat.cast_lt (α := ℝ)).mp (lt_of_le_of_lt
        (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) m.le)) h)
    obtain ⟨δ,rfl⟩ := Nat.exists_eq_add_of_le bound.le
    rw [Nat.cast_add,add_lt_add_iff_left] at h
    exact ⟨δ,rfl,(log_compare _ _).mp h⟩

theorem integer_scale (k : ℕ) :
    phi k 0 = 2^(k+4) ∧ (∀ i, IntegerGrowth k (phi k i) (phi k (i+1))) ∧
    ∃ e : ℕ, 2^e ≤ phi k (k+1) ∧ phi k (k+1) < width .star k ∧ width .star k = 2^(e+1) := by
  refine ⟨rfl,fun i => (integer_growth_iff _ _ _).mpr (growth k i),
    Nat.log 2 (phi k (k+1)),Nat.pow_log_le_self _ (by rw [phi]; exact Nat.succ_ne_zero _),?_,?_⟩
  · rw [width,add_comm 1]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) _
  · rw [width,add_comm 1]

#print axioms integer_scale
end
end IU11121.Measured

