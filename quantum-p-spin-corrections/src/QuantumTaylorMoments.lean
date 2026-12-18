module

public import QuantumTaylorEnvelope
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Set
namespace FiniteOrderHelper.QuantumLocal

lemma integer_moment_integrable {a : ℝ} (ha : 0<a) (m : ℕ) :
    IntegrableOn (fun r : ℝ => r^m*Real.exp (-(a*r))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p:=1) (s:=(m:ℝ)) (b:=a) (by linarith [Nat.cast_nonneg (α:=ℝ) m] : -1 < (m:ℝ)) one_pos ha
  convert h using 1
  ext r
  simp [Real.rpow_natCast]

lemma integer_moment {a : ℝ} (ha : 0<a) (m : ℕ) :
    (∫ r : ℝ in Ioi 0, r^m*Real.exp (-(a*r))) = (1/a)^(m+1)*(m.factorial:ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(m:ℝ)+1)
    (by positivity : 0<(m:ℝ)+1) ha
  rw [add_sub_cancel_right,Real.Gamma_nat_eq_factorial] at h
  simpa only [Real.rpow_natCast,← Nat.cast_succ] using h

/-- The integrated range-independent majorant used for FiniteOrder §5,
with exactly the two powers of entropy and p given in the article. -/
theorem taylor_moment_control {a p D C : ℝ} (ha : 0<a) (hp : 0<p)
    (hD : 0≤D) (hC : 0≤C) {S : Set ℝ} (hS : MeasurableSet S)
    (hS' : S ⊆ Ioi 0) {F : ℝ → ℝ} (hf : Measurable F)
    (hbound : ∀ r∈S, |F r| ≤ C*Real.exp (-(a*r))*(r*Real.sqrt r*D+r*(D*Real.sqrt D))) :
    IntegrableOn F S ∧
    |∫ r in S, F r| ≤ C*(D*(Real.sqrt p/a^3+1/(2*Real.sqrt p*a^2)) + D*Real.sqrt D/a^2) := by
  let A : ℝ := C*D*Real.sqrt p/2
  let B : ℝ := C*(D/(2*Real.sqrt p)+D*Real.sqrt D)
  let G (r : ℝ) := A*(r^2*Real.exp (-(a*r)))+B*(r*Real.exp (-(a*r)))
  have hG : IntegrableOn G (Ioi 0) := by
    have h₁ : IntegrableOn (fun r : ℝ => A*(r^2*Real.exp (-(a*r)))) (Ioi 0) :=
      (integer_moment_integrable ha 2).const_mul A
    have h₂ : IntegrableOn (fun r : ℝ => B*(r*Real.exp (-(a*r)))) (Ioi 0) := by
      exact ((integer_moment_integrable ha 1).const_mul B).congr (ae_of_all _ fun r => by simp only [pow_one])
    exact (h₁.add h₂).congr (ae_of_all _ fun _ => rfl)
  have hGn (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ G r := by
    have h : 0≤r := hr.le
    dsimp [G,A,B]
    positivity
  have hFg (r : ℝ) (hr : r ∈ S) : |F r| ≤ G r := by
    have hr0 : 0≤r := (hS' hr).le
    have hh := mul_le_mul_of_nonneg_left (sqrt_r_majorant hp hr0)
        (show 0 ≤ C*Real.exp (-(a*r))*D by positivity)
    have hh' : C*Real.exp (-(a*r))*(r*Real.sqrt r*D+r*(D*Real.sqrt D)) ≤ G r := by
      dsimp [G,A,B]
      have hh'' : C*Real.exp (-(a*r))*D *
          ((Real.sqrt p*r^2+r/Real.sqrt p)/2) =
        C*D*Real.sqrt p/2*(r^2*Real.exp (-(a*r)))+
          C*(D/(2*Real.sqrt p))*(r*Real.exp (-(a*r))) := by ring
      rw [hh''] at hh
      linarith only [hh,show C*Real.exp (-(a*r))*(r*Real.sqrt r*D+r*(D*Real.sqrt D)) =
         (C*Real.exp (-(a*r))*D)*(r*Real.sqrt r)+C*(D*Real.sqrt D)*(r*Real.exp (-(a*r))) by ring,
       show C*(D/(2*Real.sqrt p)+D*Real.sqrt D)*(r*Real.exp (-(a*r))) =
        C*(D/(2*Real.sqrt p))*(r*Real.exp (-(a*r)))+
          C*(D*Real.sqrt D)*(r*Real.exp (-(a*r))) by ring]
    exact (hbound r hr).trans hh'
  have hGS := hG.mono_set hS'
  have hF : IntegrableOn F S :=
    hGS.mono' hf.aestronglyMeasurable ((ae_restrict_mem hS).mono fun r h => by
      simpa only [Real.norm_eq_abs] using hFg r h)
  refine ⟨hF,?_⟩
  have hIg : (∫ r in S, G r) ≤ ∫ r in Ioi 0, G r :=
    setIntegral_mono_set hG ((ae_restrict_mem measurableSet_Ioi).mono hGn) (ae_of_all _ hS')
  calc
    _ ≤ ∫ r in S, |F r| := abs_integral_le_integral_abs
    _ ≤ ∫ r in S, G r := integral_mono_ae hF.abs hGS ((ae_restrict_mem hS).mono hFg)
    _ ≤ ∫ r in Ioi 0, G r := hIg
    _ = _ := by
      unfold G
      have h1 := integer_moment ha 1
      simp only [pow_one] at h1
      rw [integral_add ((integer_moment_integrable ha 2).const_mul A)
          (by simpa only [pow_one] using (integer_moment_integrable ha 1).const_mul B),
        integral_const_mul,integral_const_mul,integer_moment ha 2,h1]
      norm_num
      dsimp [A,B]
      ring

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.taylor_moment_control
