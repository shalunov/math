module

public import SKRealSpectralHeat
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace ENNReal lp Topology

namespace SK.PhysicalRenewal.Mehl

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive-time heat, extended constantly to nonpositive times only to
take a two-sided derivative at positive clocks. -/
def spectralOrbit (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ}
    (hC : ∀ i, -C≤ell i) (s : ℝ) : E →L[ℝ] E :=
  realSpectralHeat b ell hC (le_max_right s 0)

theorem spectralOrbit_repr (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ}
    (hC : ∀ i, -C≤ell i) (s : ℝ) (u : E) (i : I) :
    b.repr (spectralOrbit b ell hC s u) i = Real.exp (-max s 0*ell i)*b.repr u i :=
  realSpectralHeat_repr b ell hC _ u i

theorem spectralOrbit_zero (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ}
    (hC : ∀ i, -C≤ell i) (u : E) : spectralOrbit b ell hC 0 u=u := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [spectralOrbit_repr]
  simp

private theorem spectral_weight_local {C t s : ℝ} (hC : 0≤C) {ell : ℝ}
    (he : -C≤ell) (hs : s≤max t 0+1) :
    Real.exp (-max s 0*ell) ≤ Real.exp ((max t 0+1)*C) := by
  apply Real.exp_le_exp.mpr
  have hm : max s 0 ≤ max t 0+1 := max_le hs (by have := le_max_right t (0:ℝ); linarith)
  calc
    _ ≤ (max s 0)*C := by
      nlinarith only [mul_le_mul_of_nonneg_left he (le_max_right s (0:ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hC

private theorem lp_real_norm_sq (u : lp (fun _ : I => ℝ) 2) :
    ‖u‖^2 = ∑' i, (u i)^2 := by
  simpa only [ENNReal.toReal_ofNat,←Nat.cast_ofNat (R:=ℝ) (n:=2),Real.rpow_natCast,
    Real.norm_eq_abs,sq_abs] using lp.norm_rpow_eq_tsum (by simp : 0<(2:ℝ≥0∞).toReal) u

/-- Actual heat evolution is continuous in the Hilbert-space strong topology,
including at zero; the proof is dominated convergence on its exact coefficients. -/
theorem spectralOrbit_continuous (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ} (hC0 : 0≤C)
    (hC : ∀ i, -C≤ell i) (u : E) : Continuous (fun s => spectralOrbit b ell hC s u) := by
  rw [continuous_iff_continuousAt]
  intro t
  let a (s : ℝ) : E := spectralOrbit b ell hC s u
  let M : ℝ := Real.exp ((max t 0+1)*C)
  have hm : 0≤M := (Real.exp_pos _).le
  have hb : ∀ i, Real.exp (-max t 0*ell i)≤M :=
    fun i => spectral_weight_local hC0 (hC i) (by have := le_max_left t (0:ℝ); linarith)
  have hs : ∀ᶠ s : ℝ in 𝓝 t, s ≤ max t 0+1 := by
    have hh : t < max t 0+1 := by have := le_max_left t (0:ℝ); linarith
    exact (gt_mem_nhds hh).mono (fun _ h => h.le)
  have hsum : Summable (fun i => (b.repr u i)^2) := by
    have h := lp.memℓp (b.repr u)
    rw [memℓp_gen_iff (by simp : 0<(2:ℝ≥0∞).toReal)] at h
    simpa only [ENNReal.toReal_ofNat,←Nat.cast_ofNat (R:=ℝ) (n:=2),Real.rpow_natCast,
      Real.norm_eq_abs,sq_abs] using h
  have htotal : Tendsto (fun s => ∑' i,
      ((Real.exp (-max s 0*ell i)-Real.exp (-max t 0*ell i))*b.repr u i)^2)
      (𝓝 t) (𝓝 0) := by
    have hd := tendsto_tsum_of_dominated_convergence (𝓕:=𝓝 t) (hsum.mul_left ((2*M)^2))
      (f := fun s i => ((Real.exp (-max s 0*ell i)-Real.exp (-max t 0*ell i))*b.repr u i)^2)
      (g := fun _ => 0)
    rw [tsum_zero] at hd
    apply hd
    · intro i
      have hh : Continuous (fun s : ℝ =>
          ((Real.exp (-max s 0*ell i)-Real.exp (-max t 0*ell i))*b.repr u i)^2) := by fun_prop
      simpa using (hh.continuousAt (x:=t)).tendsto
    · filter_upwards [hs] with s hst i
      have he := spectral_weight_local hC0 (hC i) hst
      have hS : |Real.exp (-max s 0*ell i)-Real.exp (-max t 0*ell i)| ≤ 2*M := by
        rw [abs_le]
        constructor <;> linarith [Real.exp_pos (-max s 0*ell i), Real.exp_pos (-max t 0*ell i),hb i]
      have hP := pow_le_pow_left₀ (abs_nonneg _) hS 2
      rw [sq_abs] at hP
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      exact mul_le_mul_of_nonneg_right hP (sq_nonneg _)
  have hn (s : ℝ) : ‖a s-a t‖^2 = ∑' i,
      ((Real.exp (-max s 0*ell i)-Real.exp (-max t 0*ell i))*b.repr u i)^2 := by
    rw [←b.repr.norm_map,lp_real_norm_sq,map_sub]
    apply tsum_congr
    intro i
    rw [lp.coeFn_sub,Pi.sub_apply,spectralOrbit_repr,spectralOrbit_repr,sub_mul]
  change Tendsto a (𝓝 t) (𝓝 (a t))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp
    (htotal.congr' (.of_forall fun s => (hn s).symm))
  simp only [Real.sqrt_zero] at hroot
  exact hroot.congr' (.of_forall fun s => Real.sqrt_sq (norm_nonneg _))

#print axioms spectralOrbit_continuous

end SK.PhysicalRenewal.Mehl
