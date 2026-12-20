module

public import SKTraceSplitHS
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section


noncomputable section
open Set Filter
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl

private theorem realLp_norm_sq {I : Type*} (u : lp (fun _ : I => ℝ) 2) :
    ‖u‖^2 = ∑' i, (u i)^2 := by
  simpa only [ENNReal.toReal_ofNat,← Nat.cast_ofNat (R:=ℝ) (n:=2),Real.rpow_natCast,
    Real.norm_eq_abs,sq_abs] using lp.norm_rpow_eq_tsum (by simp : 0<(2:ℝ≥0∞).toReal) u

theorem realLp_sq_mem {I : Type*} (u : I→ℝ) :
    Memℓp u 2 ↔ Summable (fun i => (u i)^2) := by
  rw [memℓp_gen_iff (by simp : 0<(2:ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,← Nat.cast_ofNat (R:=ℝ) (n:=2),Real.rpow_natCast,
    Real.norm_eq_abs,sq_abs]

def realDiagonalApply {I : Type*} (w : I→ℝ) {C : ℝ} (h : ∀i, |w i|≤C)
    (u : lp (fun _ : I => ℝ) 2) : lp (fun _ : I => ℝ) 2 :=
  ⟨fun i => w i * u i, (realLp_sq_mem _).mpr (by
    have hS := (realLp_sq_mem (⇑u)).mp (lp.memℓp u)
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hS.mul_left (C^2))
    intro i
    have hh := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    rw [sq_abs] at hh
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _))⟩

def realDiagonalLinear {I : Type*} (w : I→ℝ) {C : ℝ} (h : ∀i, |w i|≤C) :
    (lp (fun _ : I => ℝ) 2) →ₗ[ℝ] lp (fun _ : I => ℝ) 2 where
  toFun := realDiagonalApply w h
  map_add' u v := lp.ext (funext fun i => by
    change w i*(u i+v i) = w i*u i+w i*v i
    ring)
  map_smul' r u := lp.ext (funext fun i => by
    change w i*(r*u i) = r*(w i*u i)
    ring)

theorem realDiagonal_bound {I : Type*} (w : I→ℝ) {C : ℝ} (hc : 0≤C)
    (h : ∀i, |w i|≤C) (u : lp (fun _ : I => ℝ) 2) :
    ‖realDiagonalLinear w h u‖ ≤ C*‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [realLp_norm_sq,mul_pow,realLp_norm_sq]
  have hS := (realLp_sq_mem (⇑u)).mp (lp.memℓp u)
  rw [← hS.tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro i
    change (w i * u i)^2 ≤ C^2*(u i)^2
    rw [mul_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    rw [sq_abs] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  · exact (realLp_sq_mem _).mp (lp.memℓp (realDiagonalLinear w h u))
  · exact hS.mul_left _

/-- Exact bounded multiplier of the original countable real occupation
coefficient space, with the declared uniform bound. -/
def realDiagonal {I : Type*} (w : I→ℝ) (C : ℝ) (hc : 0≤C) (h : ∀i, |w i|≤C) :
    (lp (fun _ : I => ℝ) 2) →L[ℝ] lp (fun _ : I => ℝ) 2 :=
  (realDiagonalLinear w h).mkContinuous C (realDiagonal_bound w hc h)

theorem realDiagonal_at {I : Type*} (w : I→ℝ) (C : ℝ) (hc : 0≤C) (h : ∀i, |w i|≤C)
    (u : lp (fun _ : I => ℝ) 2) (i : I) : realDiagonal w C hc h u i = w i*u i := rfl

variable {I K E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem spectral_weight_bound (ell : I→ℝ) {C t : ℝ} (hC : ∀i, -C≤ell i) (ht : 0≤t) (i : I) :
    |Real.exp (-t*ell i)| ≤ Real.exp (t*C) := by
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (hC i) ht]

/-- The actual closed Hamiltonian's Hilbert eigenframe defines its bounded
positive-time heat operator with unmodified unnormalized spectral weights.
There is no norm continuity premise at zero. -/
def realSpectralHeat (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C t : ℝ}
    (hC : ∀i,-C≤ell i) (ht : 0≤t) : E →L[ℝ] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((realDiagonal (fun i=>Real.exp (-t*ell i)) (Real.exp (t*C)) (Real.exp_pos _).le
      (spectral_weight_bound ell hC ht)).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem realSpectralHeat_repr (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C t : ℝ}
    (hC : ∀i,-C≤ell i) (ht : 0≤t) (u : E) (i : I) :
    b.repr (realSpectralHeat b ell hC ht u) i = Real.exp (-t*ell i)*b.repr u i := by
  change b.repr (b.repr.symm (realDiagonal (fun i=>Real.exp (-t*ell i)) (Real.exp (t*C))
    (Real.exp_pos _).le (spectral_weight_bound ell hC ht) (b.repr u))) i = _
  rw [b.repr.apply_symm_apply,realDiagonal_at]

theorem realSpectralHeat_norm_le (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C t : ℝ}
    (hC : ∀ i,-C≤ell i) (ht : 0≤t) : ‖realSpectralHeat b ell hC ht‖ ≤ Real.exp (t*C) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro u
  change ‖b.repr.symm (realDiagonal (fun i => Real.exp (-t*ell i)) (Real.exp (t*C))
    (Real.exp_pos _).le (spectral_weight_bound ell hC ht) (b.repr u))‖ ≤ _
  rw [b.repr.symm.norm_map,←b.repr.norm_map u]
  exact realDiagonal_bound _ (Real.exp_pos _).le (spectral_weight_bound ell hC ht) (b.repr u)

theorem realSpectralHeat_norm_sq (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C t : ℝ}
    (hC : ∀i,-C≤ell i) (ht : 0≤t) (u : E) :
    ‖realSpectralHeat b ell hC ht u‖^2 =
      ∑' i, Real.exp (-(t+t)*ell i)*(b.repr u i)^2 := by
  rw [← b.repr.norm_map,realLp_norm_sq]
  apply tsum_congr
  intro i
  rw [realSpectralHeat_repr,mul_pow,pow_two (Real.exp _),←Real.exp_add]
  congr 2
  ring

private theorem coeff_mass_across_basis (a : HilbertBasis K ℝ E) (b : HilbertBasis I ℝ E) (i : I) :
    (∑' k, ENNReal.ofReal ((b.repr (a k) i)^2)) = 1 := by
  have h (k : K) : b.repr (a k) i ^ 2 = ⟪b i,a k⟫_ℝ * ⟪a k,b i⟫_ℝ := by
    rw [b.repr_apply_apply,real_inner_comm (a k) (b i),pow_two]
  have hn (k : K) : 0≤⟪b i,a k⟫_ℝ * ⟪a k,b i⟫_ℝ := h k ▸ sq_nonneg _
  simp_rw [h]
  rw [←ENNReal.ofReal_tsum_of_nonneg hn (a.summable_inner_mul_inner (b i) (b i)),
    a.tsum_inner_mul_inner,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,ENNReal.ofReal_one]

/-- True spectral thermal weights give the same positive basis trace in
any real basis, including the literal original occupation-spin basis.
This identifies the scalar spectral partition with the canonical trace
before comparison with actual calendar kernels. -/
theorem realSpectralHeat_basis_mass (a : HilbertBasis K ℝ E) (b : HilbertBasis I ℝ E)
    (ell : I→ℝ) {C t : ℝ} (hC : ∀i,-C≤ell i) (ht : 0≤t) :
    hsMass a (realSpectralHeat b ell hC ht) = ∑' i, ENNReal.ofReal (Real.exp (-(t+t)*ell i)) := by
  have hw (k : K) : Summable (fun i => Real.exp (-(t+t)*ell i)*(b.repr (a k) i)^2) := by
    have h1 := (realLp_sq_mem (⇑(b.repr (a k)))).mp (lp.memℓp (b.repr (a k)))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (h1.mul_left (Real.exp ((t+t)*C)))
    intro i
    have h := spectral_weight_bound ell hC (add_nonneg ht ht) i
    rw [abs_of_pos (Real.exp_pos _)] at h
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hn (k : K) (i : I) : 0≤Real.exp (-(t+t)*ell i)*(b.repr (a k) i)^2 := by positivity
  unfold hsMass
  simp_rw [realSpectralHeat_norm_sq, ENNReal.ofReal_tsum_of_nonneg (hn _) (hw _),
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  rw [ENNReal.tsum_mul_left,coeff_mass_across_basis,mul_one]

#print axioms realSpectralHeat_repr
#print axioms realSpectralHeat_basis_mass

end SK.PhysicalRenewal.Mehl
