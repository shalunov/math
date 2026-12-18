module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Tactic

@[expose] public section

open InformationTheory
namespace FiniteOrderHelper.QuantumLocal

lemma klFun_ge_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x-1)^2 ≤ klFun x := by
  rcases eq_or_lt_of_le hx with rfl|hx'
  · simp [klFun]
  have hh := Real.log_le_sub_one_of_pos
    (show 0 < (Real.sqrt x)⁻¹ from inv_pos.mpr (Real.sqrt_pos.2 hx'))
  rw [Real.log_inv, Real.log_sqrt hx] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*x by positivity)
  have hsq := Real.sq_sqrt hx
  have hden : (Real.sqrt x) ≠ 0 := (Real.sqrt_pos.2 hx').ne'
  have hdiv : x*(Real.sqrt x)⁻¹ = Real.sqrt x := by field_simp [hden]; nlinarith
  unfold klFun
  nlinarith only [hmul,hdiv,hsq]

/-- Bernoulli relative entropy in the two-mass (perspective) form. -/
noncomputable def binaryKL (d u : ℝ) : ℝ :=
  u*klFun (d/u)+(1-u)*klFun ((1-d)/(1-u))

lemma binaryKL_ge_sqrt {d u : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hu : 0 < u) (hu1 : u < 1) :
    (Real.sqrt d-Real.sqrt u)^2+(Real.sqrt (1-d)-Real.sqrt (1-u))^2 ≤
      binaryKL d u := by
  have hp (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
      (Real.sqrt x-Real.sqrt y)^2 ≤ y*klFun (x/y) := by
    have hh := mul_le_mul_of_nonneg_left (klFun_ge_sqrt (div_nonneg hx hy.le)) hy.le
    have he : (Real.sqrt x-Real.sqrt y)^2 = y*(Real.sqrt (x/y)-1)^2 := by
      rw [Real.sqrt_div hx]
      field_simp [(Real.sqrt_pos.2 hy).ne']
      rw [Real.sq_sqrt hy.le]; ring
    exact he.le.trans hh
  exact add_le_add (hp d u hd hu) (hp _ _ (sub_nonneg.2 hd1) (sub_pos.2 hu1))

/-- Exact scalar bound for either a rare event or its complement; includes endpoints. -/
lemma deviation_of_binaryKL {d u D : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hu : 0 < u) (hu1 : u < 1) (hD : binaryKL d u ≤ D) :
    |d-u| ≤ 2*Real.sqrt u*Real.sqrt D+D := by
  have hh := (binaryKL_ge_sqrt hd hd1 hu hu1).trans hD
  have hsq : (Real.sqrt d-Real.sqrt u)^2 ≤ D := by
    nlinarith only [hh,sq_nonneg (Real.sqrt (1-d)-Real.sqrt (1-u))]
  have hd0 : 0 ≤ D := (sq_nonneg _).trans hsq
  have ha : |Real.sqrt d-Real.sqrt u| ≤ Real.sqrt D := by
    have h := Real.sq_sqrt hd0
    rw [← sq_abs] at hsq
    exact le_of_sq_le_sq (hsq.trans_eq h.symm) (Real.sqrt_nonneg _)
  have hfactor : d-u = (Real.sqrt d-Real.sqrt u)*(Real.sqrt d+Real.sqrt u) := by
    nlinarith only [Real.sq_sqrt hd,Real.sq_sqrt hu.le]
  rw [hfactor,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt d+Real.sqrt u)]
  have hb : Real.sqrt d+Real.sqrt u ≤ 2*Real.sqrt u+Real.sqrt D :=
    by linarith only [(le_abs_self (Real.sqrt d-Real.sqrt u)).trans ha]
  calc
    _ ≤ Real.sqrt D*(2*Real.sqrt u+Real.sqrt D) :=
      mul_le_mul ha hb (by positivity) (Real.sqrt_nonneg _)
    _ = _ := by nlinarith only [Real.sq_sqrt hd0]

/-- Exponentially useful interior bound beyond the entropy boundary layer.
    Constants 16 and 1/2 are explicit and independent of p, times and law. -/
lemma interior_of_small_entropy {d u D : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hu : 0 < u) (hu2 : u ≤ 1/2) (hD : binaryKL d u ≤ D) (hsmall : 16*D ≤ u) :
    u/2 ≤ d ∧ u/2 ≤ 1-d := by
  have hh := (binaryKL_ge_sqrt hd hd1 hu (by linarith)).trans hD
  have Hd : (Real.sqrt d-Real.sqrt u)^2 ≤ D := by
    nlinarith only [hh,sq_nonneg (Real.sqrt (1-d)-Real.sqrt (1-u))]
  have Hd' : (Real.sqrt (1-d)-Real.sqrt (1-u))^2 ≤ D := by
    nlinarith only [hh,sq_nonneg (Real.sqrt d-Real.sqrt u)]
  have haux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (h1 : (Real.sqrt x-Real.sqrt y)^2 ≤ D) (h2 : 16*D ≤ y) : y/2 ≤ x := by
    have hle : (4*|Real.sqrt x-Real.sqrt y|)^2 ≤ (Real.sqrt y)^2 := by
      rw [mul_pow,sq_abs,Real.sq_sqrt hy]
      nlinarith
    have hm := (le_abs_self (Real.sqrt y-Real.sqrt x))
    rw [abs_sub_comm] at hm
    have hg := le_of_sq_le_sq hle (Real.sqrt_nonneg _)
    have hroot : 3*Real.sqrt y/4 ≤ Real.sqrt x := by linarith
    have hp := mul_self_le_mul_self (by positivity : 0 ≤ 3*Real.sqrt y/4) hroot
    nlinarith only [hp,Real.sq_sqrt hx,Real.sq_sqrt hy,hy]
  exact ⟨(haux d u hd hu.le Hd hsmall),
    (show u/2 ≤ (1-u)/2 by linarith).trans (haux _ _ (sub_nonneg.2 hd1) (by linarith) Hd' (by linarith))⟩

/-- The last coercivity absorption in FiniteOrder lines 415–418. -/
theorem near_maximizer_entropy {D C K ε p : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hK : 0 ≤ K) (hp : 0 < p)
    (hε : ε ≤ K/p^2) (hsmall : C*Real.sqrt D ≤ 1/4)
    (hle : D ≤ C*Real.sqrt D/p+C*(D*Real.sqrt D)+ε) :
    D ≤ 2*(C^2+K)/p^2 := by
  have h1 := mul_le_mul_of_nonneg_left hsmall hD
  have h2 := sq_nonneg (Real.sqrt D/2-C/p)
  have h3 : (Real.sqrt D)^2 = D := Real.sq_sqrt hD
  have h4 : C*Real.sqrt D/p ≤ D/4+C^2/p^2 := by
    have he : (C/p)^2 = C^2/p^2 := div_pow .. 
    have hdv : C/p*Real.sqrt D = C*Real.sqrt D/p := by ring
    nlinarith only [h2,h3,he,hdv]
  have h5 : C*(D*Real.sqrt D) ≤ D/4 := by nlinarith only [h1]
  rw [mul_add,add_div, mul_div_assoc, mul_div_assoc]
  linarith only [hle,h4,h5,hε]
end FiniteOrderHelper.QuantumLocal

#print axioms FiniteOrderHelper.QuantumLocal.deviation_of_binaryKL
#print axioms FiniteOrderHelper.QuantumLocal.interior_of_small_entropy
#print axioms FiniteOrderHelper.QuantumLocal.near_maximizer_entropy
