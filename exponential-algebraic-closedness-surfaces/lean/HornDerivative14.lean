module
public import HornEuler14
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14.Horn

variable {d r : ℕ} {P : ℕ → ℕ → ℝ → ℝ → ℝ}
def smoothWedge (r : ℕ) (P : ℕ → ℕ → ℝ → ℝ → ℝ) := ∀ i < r, ∀ j < r,
  ∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) x,
  HasFDerivAt (fun w : ℝ × ℝ => P i j w.1 w.2)
    ((P (i+1) j x y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
     (P i (j+1) x y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x,y)

def basis (P : ℕ → ℕ → ℝ → ℝ → ℝ) (x y : ℝ) : Field :=
  fun i j => x^i*y^j*P i j x y

def entry (d : ℕ) (P : ℕ → ℕ → ℝ → ℝ → ℝ) (k l : ℕ) (u : Space 2) :=
  eval (allTerms d k l) (basis P (u 0 ^ d) (horn d (u 0) (u 1))) / (u 0 ^ k * u 1 ^ l)

theorem eval_lin (L : Coef) (a b : ℝ) (F G : Field) :
    eval L (fun i j => a*F i j+b*G i j) = a*eval L F + b*eval L G := by
  induction L with
  | nil => simp [eval,total]
  | cons s L ih =>
    simp only [eval,total] at ih ⊢
    rw [ih];ring

theorem bumpU (d k l : ℕ) (F : Field) :
    eval (allTerms d k l) (U d 0 F) = eval (allTerms d (k+1) l) F + k*eval (allTerms d k l) F := by
  have E : eval (allTerms d (k+1) l) F = eval (allTerms d k l) (U d k F) := by
    rw [←evalHV,←evalHV,horizontal,u_vertical]
  rw [E,u_shift d k F]
  have H := eval_lin (allTerms d k l) 1 (-(k:ℝ)) (U d 0 F) F
  simp only [one_mul,neg_mul,←sub_eq_add_neg] at H
  linarith

theorem bumpV (d k l : ℕ) (F : Field) :
    eval (allTerms d k l) (V d 0 F) = eval (allTerms d k (l+1)) F + l*eval (allTerms d k l) F := by
  rw [allTerms,←evalV,v_shift d l F]
  have H := eval_lin (allTerms d k l) 1 (-(l:ℝ)) (V d 0 F) F
  simp only [one_mul,neg_mul,←sub_eq_add_neg] at H
  linarith

/-- Logarithmic derivative of a nonzero monomial factor, with the constant
    power included. This avoids any division at a boundary point. -/
theorem logpow {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) (hf : f t ≠ 0) (k : ℕ) :
    HasDerivAt (fun z => f z ^ k) ((k:ℝ) * f t ^ k * (f' / f t)) t := by
  have H := (hasDerivAt_pow k (f t)).comp t h
  convert H using 1
  · rfl
  cases k with
  | zero => simp
  | succ k => simp [pow_succ];field_simp

private theorem logbasis (h : smoothWedge r P) {i j : ℕ} (hi : i < r) (hj : j < r)
    {f g : ℝ → ℝ} {s A C : ℝ} (hf : HasDerivAt f (f s * d * A) s)
    (hg : HasDerivAt g (g s * d * (A+C)) s) (hF : f s ∈ Ioo (0:ℝ) 2) (hG : g s ∈ Ioo (0:ℝ) (f s)) :
    HasDerivAt (fun t => basis P (f t) (g t) i j)
      (A*U d 0 (basis P (f s) (g s)) i j + C*V d 0 (basis P (f s) (g s)) i j) s := by
  let z : ℝ → ℝ × ℝ := fun t => (f t,g t)
  have hz : HasDerivAt z (f s*d*A,g s*d*(A+C)) s := HasDerivAt.prodMk hf hg
  have H := (h i hi j hj _ hF _ hG).comp_hasDerivAt (f := z) s hz
  have h1 := logpow hf hF.1.ne' i
  have h2 := logpow hg hG.1.ne' j
  have W := (h1.mul h2).mul H
  simp only [Function.comp_apply,z,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul] at W
  convert W using 1
  · rfl
  simp [U,V,basis,pow_succ,Pi.mul_apply]
  field_simp [hF.1.ne',hG.1.ne']
  ring

theorem logeval (h : smoothWedge r P) {L : Coef} (hi : ∀ s ∈ L, s.1 < r ∧ s.2.1 < r)
    {f g : ℝ → ℝ} {s A C : ℝ} (hf : HasDerivAt f (f s * d * A) s)
    (hg : HasDerivAt g (g s * d * (A+C)) s) (hF : f s ∈ Ioo (0:ℝ) 2) (hG : g s ∈ Ioo (0:ℝ) (f s)) :
    HasDerivAt (fun t => eval L (basis P (f t) (g t)))
      (A*eval L (U d 0 (basis P (f s) (g s)))+C*eval L (V d 0 (basis P (f s) (g s)))) s := by
  have H := total_deriv L (fun a t => a.2.2 * basis P (f t) (g t) a.1 a.2.1)
    (fun a => a.2.2 * (A*U d 0 (basis P (f s) (g s)) a.1 a.2.1+C*V d 0 (basis P (f s) (g s)) a.1 a.2.1))
    (fun a ha => (logbasis h (hi a ha).1 (hi a ha).2 hf hg hF hG).const_mul _)
  rw [←eval_lin]
  exact H

end EAC.ResultI.Count.HP.Geo.Corner14.Horn
end
