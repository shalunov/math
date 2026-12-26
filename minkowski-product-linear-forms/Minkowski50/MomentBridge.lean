module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Minkowski50.BallSlice
public import Minkowski50.SphereMoment
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}

lemma latit_cont : Continuous latit := by unfold latit; fun_prop
lemma latit_diff {x : ℝ} (h : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt latit (-x/latit x) x := by
  obtain ⟨h1,h2⟩ := h
  have hp : 0 < 1-x^2 := by nlinarith
  have he := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).sqrt hp.ne'
  convert! he using 1
  simp only [latit, Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat]
  ring

lemma latit_mono_diff (n j : ℕ) {x : ℝ} (h : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun y => y^(j+1) * latit y ^ (n+2))
      ((((n:ℝ)+3)+j)*(x^j * latit x ^ (n+2)) - ((n:ℝ)+2)*(x^j * latit x^n)) x := by
  have h' := latit_diff h
  obtain ⟨h1,h2⟩ := h
  have hs : 0 < 1-x^2 := by nlinarith
  have hp : 0 < latit x := sqrt_pos_of_pos hs
  have hh : latit x ^ 2 = 1 - x^2 := sq_sqrt hs.le
  convert! (((hasDerivAt_id' x).pow (j+1)).mul (h'.pow (n+2))) using 1
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [pow_add (latit x) n 2,hh,show n+2-1 = n+1 by omega,pow_succ,pow_succ]
  field_simp
  ring

lemma latit_mono_integral (n j : ℕ) :
    ((n:ℝ)+3+j)*(∫ x in (-1:ℝ)..1, x^j * latit x^(n+2)) =
    ((n:ℝ)+2)*(∫ x in (-1:ℝ)..1, x^j * latit x^n) := by
  have hc := latit_cont
  rw [← sub_eq_zero,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => y^(j+1) * latit y ^ (n+2))
      (by norm_num) (by fun_prop) (fun x hx => latit_mono_diff n j hx)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [latit]

def band (n : ℕ) : ℝ := ((n:ℝ)+2)*ballV (n+2)
lemma band_pos (n : ℕ) : 0 < band n := mul_pos (by positivity) (ballV_pos _)

lemma sphere_power {v : Euc (n+3)} (hv : ‖v‖ = 1) (j : ℕ) :
    (∫ y : Sph (n+3), ⟪v,(y:Euc (n+3))⟫^j ∂area (n+3)) =
    band n * ∫ x in (-1:ℝ)..1, x^j * latit x^n := by
  rw [sph_mono (by omega) v j,ball_slice (n:=n+2) (f:=fun x => x^j) (by omega) hv (by fun_prop),
    Nat.cast_add,Nat.cast_ofNat, mul_left_comm, latit_mono_integral]
  unfold band
  ring

lemma area_integrable {f : Sph n → ℝ} (hf : Continuous f) :
    Integrable f (area n) := by
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

lemma sphere_poly {v : Euc (n+3)} (hv : ‖v‖ = 1) (p : Polynomial ℝ) :
    (∫ y : Sph (n+3), p.eval ⟪v,(y:Euc (n+3))⟫ ∂area (n+3)) =
    band n * ∫ x in (-1:ℝ)..1, p.eval x * latit x^n := by
  have hc := latit_cont
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add,add_mul]
    have hp := p.continuous
    have hq := q.continuous
    rw [integral_add (area_integrable (by fun_prop)) (area_integrable (by fun_prop)),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ihp,ihq,mul_add]
  | monomial j a =>
    simp only [Polynomial.eval_monomial,mul_assoc]
    rw [integral_const_mul,intervalIntegral.integral_const_mul,sphere_power hv]
    ring

end Inhomogeneous
end
