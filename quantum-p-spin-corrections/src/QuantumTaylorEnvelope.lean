module

public import QuantumPower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace FiniteOrderHelper.QuantumLocal

/-- Uniform bound outside and inside the entropy boundary layer. Here D is
entropy, k is the lower free mismatch slope, and Max≤1 always. The
near-diagonal exponential loss is bounded solely by pD≤K. -/
theorem power_envelope {D k r K a : ℝ} (hD : 0≤D) (hk : 0<k) (hr : 0≤r)
    (ha : 0≤a) (ha1 : a≤1) (n : ℕ) (hn : 2≤n)
    (hpD : ((n:ℝ)+2)*D ≤ K)
    (hout : 16*D < k*r → a ≤ Real.exp (-k*r)) :
    a^n ≤ Real.exp (16*K) * Real.exp (-(k*((n:ℝ)+2)/2)*r) := by
  have hnn : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hK : 0≤K := (mul_nonneg (by positivity) hD).trans hpD
  rcases lt_or_ge (16*D) (k*r) with H|H
  · calc
      _ ≤ (Real.exp (-k*r))^n := pow_le_pow_left₀ ha (hout H) _
      _ = Real.exp ((n:ℝ)*(-k*r)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (16*K + (-(k*((n:ℝ)+2)/2)*r)) := by
        apply Real.exp_le_exp.2
        have hh := mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) (mul_nonneg hk.le hr)
        nlinarith only [hh,hK]
      _ = _ := Real.exp_add _ _
  · calc
      _ ≤ 1 := by simpa using pow_le_pow_left₀ ha ha1 n
      _ ≤ Real.exp (16*K + (-(k*((n:ℝ)+2)/2)*r)) := by
        apply Real.one_le_exp
        have hh := mul_le_mul_of_nonneg_left H (show 0≤((n:ℝ)+2)/2 by positivity)
        nlinarith only [hh,hpD,hK]
      _ = _ := Real.exp_add _ _

/-- Exact Taylor power at any time pair with the entropy-layer envelope. -/
theorem uniform_power_taylor {x y D k r K : ℝ} (hD : 0≤D) (hk : 0<k) (hr : 0≤r)
    (hx : |x|≤1) (hy : |y|≤1) (n : ℕ) (hn : 2≤n)
    (hpD : ((n:ℝ)+2)*D≤K)
    (hout : 16*D < k*r → max |x| |y| ≤ Real.exp (-k*r)) :
    |x^(n+2)-y^(n+2)-((n:ℝ)+2)*y^(n+1)*(x-y)| ≤
      (((n:ℝ)+2)*((n:ℝ)+1)/2) * Real.exp (16*K) *
       Real.exp (-(k*((n:ℝ)+2)/2)*r) * (x-y)^2 := by
  have hM : (max |x| |y|)^n ≤
      Real.exp (16*K)* Real.exp (-(k*((n:ℝ)+2)/2)*r) :=
    power_envelope hD hk hr ((abs_nonneg _).trans (le_max_left ..)) (max_le hx hy) n hn hpD hout
  refine (power_second (le_max_left ..) (le_max_right ..) n).trans ?_
  rw [mul_assoc (((n:ℝ)+2)*((n:ℝ)+1)/2) (Real.exp (16*K))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (by positivity)) (sq_nonneg _)

/-- Reduces the r^(3/2) exponential moment to integer moments at rate p. -/
lemma sqrt_r_majorant {p r : ℝ} (hp : 0<p) (hr : 0≤r) :
    r*Real.sqrt r ≤ (Real.sqrt p*r^2+r/Real.sqrt p)/2 := by
  have h0 := Real.sqrt_pos.2 hp
  apply (le_div_iff₀ (show 0<(2:ℝ) by norm_num)).2
  have h1 := mul_nonneg hr (sq_nonneg (Real.sqrt p*Real.sqrt r-1))
  have h2 := Real.sq_sqrt hr
  have h3 : (Real.sqrt p)*(r/Real.sqrt p)=r := by field_simp
  apply (le_of_mul_le_mul_left ?_ h0)
  nlinarith only [h1,h2,h3,
    congrArg (fun x : ℝ => x * r * (Real.sqrt p)^2) h2]

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.uniform_power_taylor
#print axioms FiniteOrderHelper.QuantumLocal.sqrt_r_majorant
