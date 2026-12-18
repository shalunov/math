module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Paper3.UnfrozenUpper

/-- Nonnegative eigenvalue of the generator (0 Γ; Γ −k). -/
def lambda (k G : ℝ) : ℝ := (Real.sqrt (k^2 + 4*G^2)-k)/2

theorem lambda_spec {k : ℝ} (hk : 0 < k) (G : ℝ) :
    let a := lambda k G
    0 ≤ a ∧ a*(k+a)=G^2 ∧ a ≤ G^2/k := by
  dsimp only
  have hrad : 0 ≤ k^2 + 4*G^2 := by positivity
  have hsq := Real.sq_sqrt hrad
  have hs : k ≤ Real.sqrt (k^2+4*G^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg G]
  have ha : 0 ≤ lambda k G := by unfold lambda; linarith
  have hprod : lambda k G*(k+lambda k G)=G^2 := by
    unfold lambda
    nlinarith
  refine ⟨ha,hprod,(le_div_iff₀ hk).2 ?_⟩
  nlinarith [sq_nonneg (lambda k G)]

def trace0 (k G ell : ℝ) : ℝ :=
  Real.exp (ell*lambda k G) + Real.exp (-(k+lambda k G)*ell)

def trace1 (k G ell : ℝ) : ℝ :=
  2*G/(k+2*lambda k G) *
    (Real.exp (ell*lambda k G) - Real.exp (-(k+lambda k G)*ell))

theorem noJumpBound {k ell : ℝ} (hk : 0 < k) (he : 0 ≤ ell) (G : ℝ) :
    trace0 k G ell ≤ Real.exp (ell*G^2/k) + Real.exp (-k*ell) := by
  obtain ⟨ha,_,hau⟩ := lambda_spec hk G
  unfold trace0
  apply add_le_add <;> apply Real.exp_le_exp.mpr
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hau he
  · exact mul_le_mul_of_nonneg_right (by linarith) he

/-- Includes the weight Γw for choosing the unique jump in the deleted set. -/
theorem oneJumpBound {k ell G w : ℝ} (hk : 0 < k) (he : 0 ≤ ell)
    (hG : 0 ≤ G) (hw : 0 ≤ w) :
    G*w*trace1 k G ell ≤ (2*G^2*w/k) * Real.exp (ell*G^2/k) := by
  obtain ⟨ha,_,hau⟩ := lambda_spec hk G
  have hden : 0 < k+2*lambda k G := by linarith
  have hc : 2*G/(k+2*lambda k G) ≤ 2*G/k :=
    div_le_div_of_nonneg_left (by positivity) hk (by linarith)
  have hx : Real.exp (ell*lambda k G) - Real.exp (-(k+lambda k G)*ell) ≤
      Real.exp (ell*G^2/k) := by
    rw [mul_div_assoc]
    exact (sub_le_self _ (Real.exp_nonneg _)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hau he))
  unfold trace1
  rw [← mul_assoc]
  calc
    G*w*(2*G/(k+2*lambda k G)) *
      (Real.exp (ell*lambda k G) - Real.exp (-(k+lambda k G)*ell))
      ≤ G*w*(2*G/(k+2*lambda k G))*Real.exp (ell*G^2/k) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ G*w*(2*G/k)*Real.exp (ell*G^2/k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
        (Real.exp_nonneg _)
    _ = _ := by ring

/-- On the relative near-endpoint region x≤δℓ the quadratic minority tilt
    is dominated by a linear field of stiffness γ(1−δ)ℓ. -/
theorem smallFoldedCost {ell x delta gamma : ℝ}
    (hx : 0 ≤ x) (hg : 0 ≤ gamma) (hxd : x ≤ delta*ell) :
    Real.exp (-gamma*x*(ell-x)) ≤ Real.exp (-(gamma*(1-delta)*ell)*x) := by
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg (mul_nonneg hg hx) (sub_nonneg.mpr hxd)
  nlinarith

/-- Exponentially small far-endpoint region for folded x≤ℓ/2. -/
theorem largeFoldedCost {ell x delta gamma : ℝ}
    (hell : 0 ≤ ell) (hd : 0 ≤ delta) (hg : 0 ≤ gamma)
    (hxd : delta*ell ≤ x) (hhalf : x ≤ ell/2) :
    Real.exp (-gamma*x*(ell-x)) ≤ Real.exp (-gamma*delta*ell^2/2) := by
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ delta*ell := mul_nonneg hd hell
  have h2 : 0 ≤ ell-x := by linarith
  have h3 := mul_le_mul hxd (show ell/2 ≤ ell-x by linarith) (show 0 ≤ ell/2 by positivity)
    (show 0 ≤ x from h1.trans hxd)
  nlinarith [mul_le_mul_of_nonneg_left h3 hg]

/-- Folding is exact and the sum over the two oriented tilts is an upper bound. -/
theorem unfoldCost {a b k : ℝ} :
    Real.exp (-k * min a b) ≤ Real.exp (-k*a) + Real.exp (-k*b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]; linarith [Real.exp_nonneg (-k*b)]
  · rw [min_eq_right h]; linarith [Real.exp_nonneg (-k*a)]

/-- Log of the transfer upper envelope. Factoring off the top eigenvalue
    avoids Taylor errors entirely. -/
theorem log_envelope {m z b r : ℝ} (hm : 0 < m) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (h : m ≤ Real.exp z * (1+b) + r) :
    Real.log m ≤ z+b+r := by
  have hE : 1 ≤ Real.exp z := Real.one_le_exp_iff.mpr hz
  have h' : m ≤ Real.exp z * (1+b+r) := by
    have hh := mul_nonneg (sub_nonneg.mpr hE) hr
    nlinarith
  have hpos : 0 < 1+b+r := pos_of_mul_pos_right (hm.trans_le h') (Real.exp_nonneg _)
  have hlog := Real.log_le_log hm h'
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp] at hlog
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- At k=γ(1−δ)ℓ the top eigenvalue enclosure and one deleted
    jump give respectively Γ²/[γ(1−δ)] and a width correction.
    The input `hMass` is exactly the physical path-to-trace bridge
    plus the nonnegative tail and ≥2-jump remainders. -/
theorem log_mass_from_trace {m k ell G w R : ℝ}
    (hm : 0<m) (hk : 0<k) (hell : 0≤ell) (hG : 0≤G) (hw : 0≤w) (hR : 0≤R)
    (hMass : m ≤ trace0 k G ell + G*w*trace1 k G ell + R) :
    Real.log m ≤ ell*G^2/k + 2*G^2*w/k + Real.exp (-k*ell) + R := by
  have hn := noJumpBound hk hell G
  have ho := oneJumpBound hk hell hG hw
  let z := ell*G^2/k
  let b := 2*G^2*w/k
  let r := Real.exp (-k*ell) + R
  have he : m ≤ Real.exp z * (1+b) + r := by
    dsimp [z,b,r]
    nlinarith
  have hlog := log_envelope hm (show 0≤z by dsimp [z]; positivity)
    (show 0≤r by dsimp [r]; positivity) he
  dsimp [z,b,r] at hlog
  linarith

/-- Uniform width absorption. Use `p → ∞` with w→0 at fixed δ and τ,
    never requiring p·w→0. -/
theorem absorb_width {w p A D c : ℝ} (hw : 0≤w) (hp : 0<p)
    (hA : A/p ≤ c/2) (hD : D*w ≤ c/2) :
    A*w/p + D*w^2 - c*w ≤ 0 := by
  have h := mul_nonneg hw (show 0 ≤ c-A/p-D*w by linarith)
  linarith [show w*(c-A/p-D*w) = c*w-A*w/p-D*w^2 by ring]

end Paper3.UnfrozenUpper
