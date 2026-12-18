module

public import QuantumFreeCore
public import QuantumScalar
@[expose] public section

open Filter
namespace FiniteOrderHelper.FreeQuantum
noncomputable def κ (β Γ : ℝ) := Γ*Real.tanh (β*Γ)

/-- R102 strict-thermal-pressure, lines 445–457 / FiniteOrder sec. 5.
Both parity classes, fixed positive beta and field, strictly stronger
than the source little-o(p^-2) remainder for this deterministic input. -/
theorem free_loop_two_coefficients (β Γ : ℝ) (hβ : 0<β) (hΓ : 0<Γ) :
    ∃ M : ℝ, ∀ᶠ p : ℕ in atTop,
      |(p:ℝ)^3 * ((β/2)*I β Γ p - β/(4*κ β Γ*p) -
      β*(Γ^2-κ β Γ^2)/(4*κ β Γ^3*(p:ℝ)^2))| ≤ M := by
  have hb : 0 < β*Γ := mul_pos hβ hΓ
  have hc := Real.cosh_pos (β*Γ)
  have hc1 := Real.one_lt_cosh.mpr hb.ne'
  have hs := Real.sinh_pos_iff.mpr hb
  have hk : 0 < κ β Γ := by
    unfold κ
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_pos hΓ (div_pos hs hc)
  have hx := Real.cosh_sq_sub_sinh_sq (β*Γ)
  have hz : |z β Γ| < 1 := by
    unfold z
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    nlinarith [sq_nonneg (Real.cosh (β*Γ)-1)]
  have hzid : Real.tanh (β*Γ)^2 = 1-z β Γ := by
    unfold z
    rw [Real.tanh_eq_sinh_div_cosh,div_pow]
    field_simp [hc.ne']
    nlinarith only [hx, Real.cosh_sq_sub_sinh_sq (Γ*β)]
  have hkz : κ β Γ^2 = Γ^2*(1-z β Γ) := by
    unfold κ
    rw [mul_pow,hzid]
  let A := 1/(2*κ β Γ)
  let B := (Γ^2-κ β Γ^2)/(2*κ β Γ^3)
  have ha : Real.tanh (β*Γ)/(2*Γ) = (1-z β Γ)*A := by
    dsimp [A]
    field_simp [hΓ.ne',hk.ne']
    unfold κ
    linear_combination Γ*hzid
  have hb' : z β Γ*A = (1-z β Γ)*B := by
    dsimp [A,B]
    field_simp [hk.ne']
    linear_combination hkz
  obtain ⟨M,hM⟩ := cubic_remainder_of_recurrence hz ha hb' (recurrence β Γ hΓ)
  refine ⟨(β/2)*M, ?_⟩
  filter_upwards [hM,eventually_ge_atTop 1] with p H hp
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hfactor : (p:ℝ)^3*((β/2)*I β Γ p - β/(4*κ β Γ*p) -
      β*(Γ^2-κ β Γ^2)/(4*κ β Γ^3*(p:ℝ)^2)) =
     β/2*((p:ℝ)^3*(I β Γ p - A/p - B/(p:ℝ)^2)) := by
    dsimp [A,B]
    field_simp
    ring
  rw [hfactor,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β/2)]
  exact mul_le_mul_of_nonneg_left H (by positivity)
end FiniteOrderHelper.FreeQuantum
#print axioms FiniteOrderHelper.FreeQuantum.free_loop_two_coefficients
