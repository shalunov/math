module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section


noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ENNReal Nat lp

namespace SK.PhysicalRenewal.Mehl

private theorem powerSeries_summable {c : ℕ → ℝ} (hc : Summable (fun n => |c n|))
    {z : ℝ} (hz : |z| ≤ 1) : Summable (fun n => c n*z^n) := by
  apply hc.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)

private theorem head_zero_of_series {c : ℕ → ℝ} (hc : Summable (fun n => |c n|))
    (h : ∀ z : ℝ, 0<z → z<1 → (∑' n, c n*z^n) = 0) :
    c 0 = 0 := by
  have hev : ∀ᶠ z : ℝ in 𝓝[>] 0, 0<z ∧ z<1 := by
    have h₁ : ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
    have h₂ : ∀ᶠ z : ℝ in 𝓝 (0:ℝ), z ∈ Iio (1:ℝ) := Iio_mem_nhds zero_lt_one
    exact h₁.and (h₂.filter_mono nhdsWithin_le_nhds)
  have hdom : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ n, ‖c n*z^n‖ ≤ |c n| :=
    hev.mono fun z hz n => by
      rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hz.1.le]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz.1.le hz.2.le)
  have hterm (n : ℕ) : Tendsto (fun z => c n*z^n) (𝓝[>] (0:ℝ)) (𝓝 (c n*0^n)) :=
    (show Continuous (fun z => c n*z^n) by fun_prop).continuousAt.continuousWithinAt
  have hD := tendsto_tsum_of_dominated_convergence hc hterm hdom
  have hG : (∑' n : ℕ, c n*(0:ℝ)^n) = c 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  rw [hG] at hD
  have hzero : Tendsto (fun z : ℝ => ∑' n, c n*z^n) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun z hz => (h z hz.1 hz.2).symm)
  exact tendsto_nhds_unique hD hzero

/-- A genuinely summable real power series cannot vanish on a real
punctured interval without all coefficients vanishing. Coefficients are
removed in order, using only dominated convergence at zero, not a formal
differentiation of an unchecked series. -/
theorem powerSeries_coeff_zero {c : ℕ → ℝ} (hc : Summable (fun n => |c n|))
    (h : ∀ z : ℝ, 0<z → z<1 → (∑' n, c n*z^n) = 0) :
    ∀ n, c n = 0 := by
  have hS (k : ℕ) : ∀ z : ℝ, 0<z → z<1 → (∑' n, c (n+k)*z^n) = 0 := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
        intro z hp hlt
        have hcK : Summable (fun n => |c (n+k)|) := (summable_nat_add_iff k).mpr hc
        have hzK : c k = 0 := by simpa only [zero_add] using head_zero_of_series hcK ih
        have hsum := powerSeries_summable hcK (show |z|≤1 by
          simpa [abs_of_nonneg hp.le] using hlt.le)
        have he := hsum.tsum_eq_zero_add
        simp only [ih z hp hlt, pow_zero, mul_one, zero_add, hzK] at he
        have hr (n : ℕ) : c (n+1+k)*z^(n+1) = z*(c (n+(k+1))*z^n) := by
          rw [show n+1+k=n+(k+1) by omega,pow_succ]
          ring
        simp_rw [hr,tsum_mul_left] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hp.ne'
  intro k
  have hh := head_zero_of_series ((summable_nat_add_iff k).mpr hc) (hS k)
  simpa using hh

/-- Genuine one-mode occupation coefficients in the conventional real
orthonormal number basis; the factor at occupation zero is 1. -/
def fockAmplitude (z : ℝ) (n : ℕ) : ℝ := z^n/Real.sqrt (n.factorial : ℝ)

private theorem amp_mul (z w : ℝ) (n : ℕ) :
    fockAmplitude z n * fockAmplitude w n = (z*w)^n/(n.factorial : ℝ) := by
  unfold fockAmplitude
  rw [div_mul_div_comm,←mul_pow,←pow_two,Real.sq_sqrt (by positivity)]

abbrev OneModeFock := lp (fun _ : ℕ => ℝ) 2

def fockCoherent (z : ℝ) : OneModeFock :=
  ⟨fockAmplitude z, memℓp_gen (by
    simp only [show (2:ℝ≥0∞).toReal=2 by norm_num,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    simp_rw [pow_two,amp_mul]
    exact Real.summable_pow_div_factorial (z*z))⟩

theorem fockCoherent_at (z : ℝ) (n : ℕ) : fockCoherent z n = fockAmplitude z n := rfl

/-- Exact Gram kernel of the real one-mode occupation coherent family. -/
theorem fockCoherent_inner (z w : ℝ) : ⟪fockCoherent z,fockCoherent w⟫_ℝ = Real.exp (z*w) := by
  change (∑' n, ⟪fockCoherent z n,fockCoherent w n⟫_ℝ) = _
  simp_rw [Real.inner_apply,fockCoherent_at,amp_mul]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- The original one-mode Fock coherent probes are total in actual ℓ². -/
theorem fockCoherent_dense : Dense ((Submodule.span ℝ (range fockCoherent)) : Set OneModeFock) := by
  let K : Submodule ℝ OneModeFock := Submodule.span ℝ (range fockCoherent)
  have hK : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    let c (n : ℕ) := u n / Real.sqrt (n.factorial : ℝ)
    have hc : Summable (fun n => |c n|) := by
      have hp : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
        rw [Real.holderConjugate_iff]
        norm_num
      have hh := lp.summable_mul hp u (fockCoherent 1)
      simp only [Real.norm_eq_abs,fockCoherent_at,fockAmplitude,one_pow] at hh
      simpa only [c,div_eq_mul_inv,abs_mul,one_div,abs_one,one_mul] using hh
    have hz (z : ℝ) : (∑' n, c n*z^n) = 0 := by
      have ho : ⟪u,fockCoherent z⟫_ℝ = 0 :=
        (K.mem_orthogonal' u).mp hu _ (Submodule.subset_span ⟨z,rfl⟩)
      change (∑' n, ⟪u n, fockCoherent z n⟫_ℝ) = 0 at ho
      simp_rw [Real.inner_apply,fockCoherent_at,fockAmplitude] at ho
      convert ho using 1
      exact tsum_congr (fun n => by unfold c; ring)
    have hzero := powerSeries_coeff_zero hc (fun z _ _ => hz z)
    rw [Submodule.mem_bot]
    ext n
    have hzn : u n / Real.sqrt (n.factorial : ℝ) = 0 := hzero n
    change u n = 0
    exact (div_eq_zero_iff.mp hzn).resolve_right (by positivity)
  rw [dense_iff_closure_eq]
  change (K.topologicalClosure : Set OneModeFock) = univ
  rw [←K.orthogonal_orthogonal_eq_closure,hK,Submodule.bot_orthogonal_eq_top,Submodule.top_coe]

#print axioms powerSeries_coeff_zero
#print axioms fockCoherent_inner
#print axioms fockCoherent_dense

end SK.PhysicalRenewal.Mehl
