module

public import FrozenFeatureParams
public import Paper3.Crossings

@[expose] public section

noncomputable section
open MeasureTheory Filter Finset ProbabilityTheory
open scoped Classical

namespace Paper3.FrozenUpper

/-- Exact finite-volume defective-trace bound in normalized pressure units. -/
theorem defective_rate_tail {n p k : ℕ} (hn : 0<n) (hk : 0<k)
    {L Γ A s u θ : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (hA : 0<A) (hs : 0≤s) (hu : 0≤u)
    (hθ : 0<θ) (hθ' : θ≤1) (R : ℕ) (hR : 2*R≤n) (eps : ℝ) :
    let d := (R:ℝ)/n
    (disorder n p).real
      {g | (∀ y, |U g y|≤n*A) ∧
        Real.exp (n*(defectRate L Γ s A u d θ k+eps)) ≤ Cut.piece L Γ g (defective p L R s)} ≤
      Real.exp (-((n:ℝ)*θ*eps)) := by
  dsimp only
  let d := (R:ℝ)/n
  let z := s+2/Real.sqrt k
  let B := Real.exp (n*(k:ℝ)*High.h d)
  let x := (n:ℝ)*((1/θ)*Real.log 2+(k:ℝ)*High.h d/θ+θ*L^2*z^2/4+eps)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb (y : Spin n) : ((hammingBall y R).card : ℝ)^k ≤ B := by
    have he : hammingBall y R = Cut.ball y R := by
      ext x
      simp [hammingBall,Cut.ball,Cut.d_sym x y]
    have hh : ((hammingBall y R).card : ℝ) ≤ Real.exp (n*High.h d) := by
      rw [he]
      exact Cut.ball_bound hn hR y
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hh _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h := defective_tail (n:=n) (p:=p) (k:=k) hn hk hL hΓ
    (mul_pos hn' hA) hs hu hθ hθ' R x hb
  dsimp only at h
  have hc : 0 < activeMass L Γ u := by
    unfold activeMass
    have h := Real.one_le_cosh (L*Γ)
    positivity
  have he : Real.exp (2*L*(n*A)/Real.sqrt k+u*R)*(activeMass L Γ u/2)^n*Real.exp x =
      Real.exp (n*(defectRate L Γ s A u d θ k +eps)) := by
    have hpow : (activeMass L Γ u/2)^n = Real.exp (n*(Real.log (activeMass L Γ u) - Real.log 2)) := by
      rw [← Real.log_div hc.ne' (by norm_num), Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hpow,← Real.exp_add,← Real.exp_add]
    congr 1
    dsimp [defectRate,cost,d,z,x]
    field_simp [hn'.ne',hθ.ne',show Real.sqrt (k:ℝ) ≠ 0 by positivity]
    <;> ring
  rw [he] at h
  refine h.trans_eq ?_
  have htwo : (2:ℝ)^n = Real.exp (n*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [htwo,show B = Real.exp (n*(k:ℝ)*High.h d) from rfl,← Real.exp_add,← Real.exp_add]
  congr 1
  dsimp [x,z]
  field_simp [hθ.ne']
  <;> ring

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.defective_rate_tail
