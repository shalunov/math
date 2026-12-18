module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Topology
namespace FiniteOrderHelper.FreeQuantum

/-- A two-step affine recursion with an eventually strictly contracting
coefficient and a convergent forcing term is eventually bounded. -/
lemma bounded_two_step {E Q F : ℕ → ℝ} {z d : ℝ} (hz : |z| < 1)
    (hQ : Tendsto Q atTop (𝓝 z)) (hF : Tendsto F atTop (𝓝 d))
    (hrec : ∀ᶠ n in atTop, E (n+2) = Q n * E n + F n) :
    ∃ M : ℝ, ∀ᶠ n in atTop, |E n| ≤ M := by
  let q := (1+|z|)/2
  have hq : |z| < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := le_trans (abs_nonneg _) hq.le
  have h₁ := hQ.abs.eventually_lt_const hq
  have h₂ := hF.abs.eventually_lt_const (show |d| < |d|+1 by linarith)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((h₁.and h₂).and hrec)
  let M := max (max |E K| |E (K+1)|) ((|d|+1)/(1-q))
  have hm : (|d|+1)/(1-q) ≤ M := le_max_right ..
  have hM : |d|+1 ≤ M*(1-q) := (div_le_iff₀ (by linarith : 0<1-q)).mp hm
  have h_all : ∀ j : ℕ, |E (K+j)| ≤ M := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simpa using (le_trans (le_max_left ..) (le_max_left ..) : |E K| ≤ M)
    | one => exact le_trans (le_max_right ..) (le_max_left ..)
    | more j ih _ =>
      have H := hK (K+j) (by omega)
      rw [show K+(j+2)=(K+j)+2 by omega,H.2]
      calc
        _ ≤ |Q (K+j) * E (K+j)| + |F (K+j)| := abs_add_le .. 
        _ ≤ q*M + (|d|+1) := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul H.1.1.le ih (abs_nonneg _) hq0) H.1.2.le
        _ ≤ M := by linarith
  exact ⟨M,eventually_atTop.2 ⟨K, fun n hn => by simpa [Nat.add_sub_of_le hn] using h_all (n-K)⟩⟩

/-- This gives a quantitative O(p⁻³) remainder, uniform over both parities. -/
theorem cubic_remainder_of_recurrence {I : ℕ → ℝ} {t z A B : ℝ}
    (hz : |z| < 1) (hA : t = (1-z)*A) (hB : z*A = (1-z)*B)
    (hr : ∀ n : ℕ, ((n:ℝ)+2)*I (n+2)=t+((n:ℝ)+1)*z*I n) :
    ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)^3*(I n-A/n-B/(n:ℝ)^2)| ≤ M := by
  let E (n : ℕ) := (n:ℝ)^3 * I n - (n:ℝ)^2*A - (n:ℝ)*B
  let Q (n : ℕ) := z*(1+1/(n:ℝ))*(1+2/(n:ℝ))^2
  let F (n : ℕ) := B*((2+z) + (4+4*z)/(n:ℝ) + 4*z*(1/(n:ℝ))^2)
  have h1 := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1
  have h2 := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 2
  have h3 := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (4+4*z)
  have hQ : Tendsto Q atTop (𝓝 z) := by
    simpa [Q] using ((h1.const_add 1).const_mul z).mul ((h2.const_add 1).pow 2)
  have hF : Tendsto F atTop (𝓝 (B*(2+z))) := by
    simpa [F] using ((h3.const_add (2+z)).add ((h1.pow 2).const_mul (4*z))).const_mul B
  have hrec : ∀ᶠ n in atTop, E (n+2) = Q n * E n + F n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [E, Q, F, Nat.cast_add, Nat.cast_ofNat]
    field_simp [hn']
    rw [hA] at *
    linear_combination ((n:ℝ)+2)^2*(n:ℝ)^2 * hr n +
      ((n:ℝ)+2)^2*(n:ℝ)*hB
  obtain ⟨M,hM⟩ := bounded_two_step hz hQ hF hrec
  refine ⟨M, ?_⟩
  filter_upwards [hM,eventually_ge_atTop 1] with n hn hn1
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  convert hn using 2
  dsimp [E]
  field_simp <;> ring

end FiniteOrderHelper.FreeQuantum
#print axioms FiniteOrderHelper.FreeQuantum.cubic_remainder_of_recurrence
