module

public import QuantumCumulantScalars
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped Topology
namespace FiniteOrderHelper.QuantumLocal

/-- Exact p²-scaled log computation once centered exponential Taylor and
second-moment convergence are available. No assumed cgf differentiability. -/
theorem centered_log_limit (Z V : ℕ → ℝ) {v K C : ℝ}
    (hC : 0≤C) (hK : 0≤K)
    (hV : Tendsto V atTop (𝓝 v))
    (hB : ∀ᶠ n in atTop, 1≤Z n ∧ 0≤V n ∧ V n≤K)
    (hE : ∀ᶠ n : ℕ in atTop, |Z n-1-V n/(2*(n:ℝ)^2)|≤C/(n:ℝ)^3) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*Real.log (Z n)) atTop (𝓝 (v/2)) := by
  let R (n : ℕ) := (n:ℝ)^2*Real.log (Z n)-V n/2
  let M := K/2+C
  have hM : 0≤M := by dsimp [M]; linarith
  let B (n : ℕ) := C/(n:ℝ)+(M^2/2)/(n:ℝ)^2
  have hBound : ∀ᶠ n in atTop, |R n|≤ B n := by
    filter_upwards [hB,hE,eventually_ge_atTop 1] with n H E hn
    let p : ℝ := n
    let y : ℝ := Z n - 1
    have hp : 1≤p := by dsimp [p]; exact_mod_cast hn
    have hp0 : 0<p := by linarith
    have hy : 0≤y := sub_nonneg.2 H.1
    have hupper : y ≤ M/p^2 := by
      have h := (abs_le.mp E).2
      have hpow : C/p^3 ≤ C/p^2 := by
        apply div_le_div_of_nonneg_left hC (by positivity)
        nlinarith only [mul_nonneg (show 0≤p-1 by linarith) (sq_nonneg p)]
      have hv : V n/(2*p^2) ≤ K/(2*p^2) :=
        div_le_div_of_nonneg_right H.2.2 (by positivity)
      have heq : M/p^2 = K/(2*p^2)+C/p^2 := by dsimp [M]; ring
      rw [heq]
      dsimp [y,p] at *
      linarith only [h,hpow,hv]
    have hlog : |Real.log (Z n)-y|≤y^2/2 := by
      have hh := log_increment_close hy
      have he : 1+y=Z n := by dsimp [y]; ring
      rwa [he] at hh
    have hRT : R n=p^2*(Real.log (Z n)-y)+p^2*(y-V n/(2*p^2)) := by
      dsimp [R,p]
      field_simp [hp0.ne']
      <;> ring
    have hfirst : p^2*|Real.log (Z n)-y|≤(M^2/2)/p^2 := by
      have hg := pow_le_pow_left₀ hy hupper 2
      have hh := mul_le_mul_of_nonneg_left hlog (sq_nonneg p)
      have hh' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ)≤2))
        (sq_nonneg p)
      have he : p^2*((M/p^2)^2/2)=(M^2/2)/p^2 := by field_simp [hp0.ne'] <;> ring
      exact hh.trans (hh'.trans_eq he)
    have hsecond : p^2*|y-V n/(2*p^2)|≤ C/p := by
      have he : p^2*(C/p^3)=C/p := by field_simp [hp0.ne'] <;> ring
      exact (mul_le_mul_of_nonneg_left E (sq_nonneg p)).trans_eq he
    rw [hRT]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg p)]
    dsimp [B,p] at *
    linarith only [hfirst,hsecond]
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have h₁ := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) C
    have h₂ := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
    convert h₁.add ((h₂.pow 2).const_mul (M^2/2)) using 1
    · ext n
      dsimp [B]
      ring
    · simp
  have hR : Tendsto R atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hBlim.neg) hBlim
    · exact hBound.mono (fun n hn => (abs_le.mp hn).1)
    · exact hBound.mono (fun n hn => (abs_le.mp hn).2)
  have hOut := hR.add (hV.div_const 2)
  convert hOut using 1
  · ext n
    dsimp [R]
    ring
  · simp

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.centered_log_limit
