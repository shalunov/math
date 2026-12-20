module
public import SKNativeDeficitEnvelope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
open Set
open scoped ENNReal Classical
namespace SKCold.Deficit

/-- Identification of the actual smaller quadratic root from nonzero
susceptibility and the original cap, with no large-branch ambiguity. -/
theorem root_of_cap_reciprocal {S r : ℝ} (hS : 0<S) (hCap : S≤1) (hr : 0≤r)
    (hEq : S+S⁻¹=2+r) : S=root r := by
  have hq : S^2+1=(2+r)*S := by
    have h := congrArg (fun x : ℝ=>x*S) hEq
    rw [add_mul,inv_mul_cancel₀ hS.ne'] at h
    nlinarith only [h]
  let X := 2+r-2*S
  have hX : 0≤X := by dsimp [X]; linarith
  have hXX : X^2=r*(r+4) := by dsimp [X]; nlinarith only [hq]
  have hR : Real.sqrt (r*(r+4))=X := hXX ▸ Real.sqrt_sq hX
  unfold root
  rw [hR]
  dsimp [X]
  ring

theorem root_hasDeriv {r : ℝ} (hr : 0<r) :
    HasDerivAt root ((1-(r+2)/Real.sqrt (r*(r+4)))/2) r := by
  have hi := hasDerivAt_id r
  have ha := hi.add_const 4
  have hp := hi.mul ha
  have hh : 0<r*(r+4) := by positivity
  have hd := (((hi.const_add 2).sub (hp.sqrt hh.ne')).div_const 2)
  have hD : 0<Real.sqrt (r*(r+4)) := Real.sqrt_pos.mpr hh
  have he :
      (1-(r+2)/Real.sqrt (r*(r+4)))/2 =
      (1-(1*(r+4)+r*1)/(2*Real.sqrt (r*(r+4))))/2 := by
    field_simp [hD.ne']
    ring
  rw [he]
  exact hd

/-- The first two positive terms of the binomial bound, proved by one
finite polynomial inequality, not by expansion of an infinite series. -/
theorem root_deriv_saving {r : ℝ} (hr : 0<r) :
    (r+2)^(-2:ℤ)+3*(r+2)^(-4:ℤ)≤-deriv root r := by
  let X := r+2
  let d := Real.sqrt (r*(r+4))
  let y := 4/X^2
  let q := 1+y/2+3*y^2/8
  have hX : 0<X := by dsimp [X]; linarith
  have hd : 0<d := Real.sqrt_pos.mpr (by positivity)
  have hs : d^2=r*(r+4) := Real.sq_sqrt (by positivity)
  have hy : 0<y := div_pos (by norm_num) (sq_pos_of_pos hX)
  have hq : 0<q := by dsimp [q]; positivity
  have hpoly : q^2*(1-y)≤1 := by
    have he : 1-q^2*(1-y)=5*y^3/8+15*y^4/64+9*y^5/64 := by unfold q; ring
    have h₃ : 0≤5*y^3/8 := by positivity
    have h₄ : 0≤15*y^4/64 := by positivity
    have h₅ : 0≤9*y^5/64 := by positivity
    linarith only [he,h₃,h₄,h₅]
  have hfactor : d^2=X^2*(1-y) := by
    rw [hs]
    unfold y X
    field_simp [hX.ne']
    ring
  have hb : (q*d)^2≤X^2 := by
    rw [mul_pow,hfactor,show q^2*(X^2*(1-y))=X^2*(q^2*(1-y)) by ring]
    exact mul_le_of_le_one_right (sq_nonneg X) hpoly
  have hqD : q*d≤X := by
    by_contra! h
    exact (not_lt_of_ge hb) (sq_lt_sq' (by linarith only [mul_pos hq hd,hX] : -(q*d)<X) h)
  have hRatio : q≤X/d := (le_div_iff₀ hd).mpr hqD
  have he : X^(-2:ℤ)+3*X^(-4:ℤ)=(q-1)/2 := by
    unfold q y
    simp only [zpow_neg]
    field_simp [hX.ne']
    ring
  rw [(root_hasDeriv hr).deriv]
  change X^(-2:ℤ)+3*X^(-4:ℤ)≤-((1-X/d)/2)
  rw [he]
  linarith only [hRatio]

theorem root_deriv_saving_rat {r : ℝ} (hr : 0<r) :
    1/(r+2)^2+3/(r+2)^4≤-deriv root r := by
  rw [one_div]
  have h := root_deriv_saving hr
  change ((r+2)^(2:ℕ))⁻¹+3*((r+2)^(4:ℕ))⁻¹≤-deriv root r at h
  rw [div_eq_mul_inv]
  exact h

/-- The exact first rational term and the far-endpoint fourth-power
term in R102 sklt-rational, before substituting any cell parameters. -/
theorem root_increment_lower {r h : ℝ} (hr : 0<r) (hh : 0≤h) :
    h/((2+r)*(2+r+h))+3*h/(2+r+h)^4≤root r-root (r+h) := by
  let C := 2+r+h
  let H := fun u=>root u-(2+u)⁻¹+(3/C^4)*u
  have hC : 0<C := by dsimp [C]; linarith
  have Hd (u : ℝ) (hu : u∈Icc r (r+h)) :
      HasDerivAt H (deriv root u+1/(2+u)^2+3/C^4) u := by
    have hp : 0<u := hr.trans_le hu.1
    have hd : 0<2+u := by linarith
    have ht := root_hasDeriv hp
    have he := (((hasDerivAt_id u).const_add 2).inv hd.ne')
    have hf := ((ht.sub he).add ((hasDerivAt_id u).const_mul (3/C^4)))
    rw [ht.deriv]
    have heq :
        (1-(u+2)/Real.sqrt (u*(u+4)))/2+1/(2+u)^2+3/C^4 =
        (1-(u+2)/Real.sqrt (u*(u+4)))/2-(-1/(2+u)^2)+(3/C^4)*1 := by ring
    rw [heq]
    exact hf

  have hneg (u : ℝ) (hu : u∈Icc r (r+h)) :
      deriv root u+1/(2+u)^2+3/C^4≤0 := by
    have hu0 : 0<u := hr.trans_le hu.1
    have h2u : 0<2+u := by linarith
    have hpow : (2+u)^4≤C^4 := pow_le_pow_left₀ (le_of_lt h2u) (by dsimp [C]; linarith [hu.2]) _
    have hcomp : 3/C^4≤3/(2+u)^4 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos h2u _) hpow
    have J := root_deriv_saving_rat hu0
    rw [add_comm 2 u] at hcomp
    rw [add_comm 2 u]
    linarith only [J,hcomp]
  have hAnti : AntitoneOn H (Icc r (r+h)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun u hu=>(Hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu=>(Hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(Hd u (interior_subset hu)).deriv]
      exact hneg u (interior_subset hu)
  have he := hAnti ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
  have hR : 0<2+r := by linarith
  have h₁ : h/((2+r)*(2+r+h))=(2+r)⁻¹-(2+r+h)⁻¹ := by
    field_simp [hR.ne',hC.ne']
    ring
  rw [h₁]
  change (2+r)⁻¹-(2+r+h)⁻¹+3*h/C^4≤_
  dsimp only [H] at he
  rw [←add_assoc 2 r h] at he
  linarith only [he,show (3/C^4)*(r+h)-(3/C^4)*r=3*h/C^4 by ring]

/-- Used to integrate the two source testing kernels after the analytic
Jensen estimate. No rounding enters this pointwise relation. -/
theorem root_increment_physical_test {M s h k kHi a b c : ℝ}
    (hM : 0<M) (hs : 0<s) (hk : 0<k) (ha : 0<a) (_hb : 0<b) (hc : 0<c)
    (hH : 0≤h) (hLo : k*s^2/(s^2+a^2)≤h) (hHi : h≤kHi)
    (hB : b^2=2*M) (hC : c^2=(2+kHi)*M) :
    k*M^2*s^2/((s^2+a^2)*(s^2+b^2)*(s^2+c^2))+
      3*k*M^4*s^2/((s^2+a^2)*(s^2+c^2)^4)≤
        root (s^2/M)-root (s^2/M+h) := by
  let X := 2+s^2/M
  let Y := X+h
  let T := (s^2+c^2)/M
  have hh : 0<X := by dsimp [X]; positivity
  have hY : 0<Y := add_pos_of_pos_of_nonneg hh hH
  have hYT : Y≤T := by
    dsimp [Y,X,T]
    rw [hC,add_div,mul_div_cancel_right₀ _ hM.ne']
    linarith
  have hT : 0<T := hY.trans_le hYT
  have hnum : 0≤k*s^2/(s^2+a^2) := by positivity
  have e₁ : k*M^2*s^2/((s^2+a^2)*(s^2+b^2)*(s^2+c^2)) =
      (k*s^2/(s^2+a^2))/(X*T) := by
    have ha' : 0<s^2+a^2 := by positivity
    have hc' : 0<s^2+c^2 := by positivity
    dsimp [X,T]
    rw [hB]
    field_simp [hM.ne',ha'.ne',hc'.ne',ne_of_gt (by positivity : 0<2*M+s^2)]
    ring
  have e₂ : 3*k*M^4*s^2/((s^2+a^2)*(s^2+c^2)^4) =
      3*(k*s^2/(s^2+a^2))/T^4 := by
    dsimp [T]
    have ha' : 0<s^2+a^2 := by positivity
    have hc' : 0<s^2+c^2 := by positivity
    field_simp [hM.ne',ha'.ne',hc'.ne']
  rw [e₁,e₂]
  apply le_trans _ (root_increment_lower (div_pos (sq_pos_of_pos hs) hM) hH)
  change (k*s^2/(s^2+a^2))/(X*T)+3*(k*s^2/(s^2+a^2))/T^4≤h/(X*Y)+3*h/Y^4
  apply add_le_add
  · exact (div_le_div_of_nonneg_left hnum (mul_pos hh hY) (mul_le_mul_of_nonneg_left hYT hh.le)).trans
      (div_le_div_of_nonneg_right hLo (mul_nonneg hh.le hY.le))
  · exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hnum) (pow_pos hY _)
      (pow_le_pow_left₀ hY.le hYT _)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLo (by norm_num)) (pow_nonneg hY.le _))

end SKCold.Deficit
end
#print axioms SKCold.Deficit.root_of_cap_reciprocal
#print axioms SKCold.Deficit.root_increment_lower
#print axioms SKCold.Deficit.root_increment_physical_test
