module
public import SignedTest
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! # Independence of the signed antisymmetric prices, even modulo affine prices

After multiplying by p and removing the affine terms, the remaining functions
are exactly log (1 + c * r ^ p), with r = (d-1)⁻¹ and c = d²-1.
The first derivatives suffice: subtract the common constant at +∞ and
divide by the slowest remaining exponential. No pole calculation is needed.
-/
open Filter Topology
noncomputable section
namespace Signed

def tailLog (c r p : ℝ) := Real.log (1 + c * r ^ p)
def slope (c r p : ℝ) := c * Real.log r * r ^ p / (1 + c * r ^ p)

lemma analytic_tail {c r p : ℝ} (hc : 0 < c) (hr : 0 < r) :
    AnalyticAt ℝ (tailLog c r) p := by
  have ha : AnalyticAt ℝ (fun x : ℝ => r ^ x) p := by
    simp_rw [Real.rpow_def_of_pos hr]
    fun_prop
  exact (analyticAt_const.add (analyticAt_const.mul ha)).log
    (show 0 < 1 + c * r ^ p by positivity)

lemma deriv_tail {c r p : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (tailLog c r) (slope c r p) p := by
  have he : HasDerivAt (fun x : ℝ => r ^ x) (r ^ p * Real.log r) p := by
    simpa using (hasDerivAt_const p r).rpow (hasDerivAt_id' p) hr
  have h := (((he.const_mul c).const_add 1).log
    (show (1:ℝ) + c * r ^ p ≠ 0 by positivity))
  unfold slope tailLog
  convert h using 1
  ring

lemma slope_limit {c r : ℝ} (hr : 0 < r) (hl : r < 1) :
    Tendsto (fun n : ℕ => slope c r n) atTop (𝓝 0) := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hl
  have ha := (hh.const_mul (c * Real.log r)).div ((hh.const_mul c).const_add (1:ℝ))
    (by simp)
  simpa only [slope,Real.rpow_natCast,mul_zero,add_zero,div_one] using! ha

lemma slope_scaled {c r b : ℝ} (hr : 0 < r) (hl : r < 1) (hb : 0 < b)
    {l : ℝ} (he : Tendsto (fun n : ℕ => (r / b) ^ n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => slope c r n / b ^ n) atTop (𝓝 (c * Real.log r * l)) := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hl
  have ha := (he.const_mul (c * Real.log r)).div ((hh.const_mul c).const_add (1:ℝ))
    (by simp)
  rw [mul_zero, add_zero, div_one] at ha
  refine ha.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply,slope,Real.rpow_natCast,div_pow]
  ring

theorem tailLog_independent {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (c r w : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i) (hr : ∀ i ∈ s, 0 < r i)
    (hl : ∀ i ∈ s, r i < 1) (hi : Set.InjOn r s) (hw : ∀ i ∈ s, w i ≠ 0)
    (a b : ℝ) :
    ¬ ∀ p ∈ Set.Ioo (1:ℝ) 2, ∑ i ∈ s, w i * tailLog (c i) (r i) p = a * p + b := by
  classical
  intro h
  have hA : AnalyticOnNhd ℝ (fun p => ∑ i ∈ s, w i * tailLog (c i) (r i) p) Set.univ := by
    intro p _
    apply Finset.analyticAt_fun_sum
    exact fun i h => analyticAt_const.mul (analytic_tail (hc i h) (hr i h))
  have hB : AnalyticOnNhd ℝ (fun p : ℝ => a * p + b) Set.univ := by
    intro p _
    fun_prop
  have hall : (fun p => ∑ i ∈ s, w i * tailLog (c i) (r i) p) =
      (fun p => a * p + b) :=
    hA.eq_of_eventuallyEq hB
      (z₀:= (3:ℝ)/2) (by
        filter_upwards [Ioo_mem_nhds (by norm_num : (1:ℝ) < 3/2)
          (by norm_num : (3:ℝ)/2 < 2)] with x hx
        exact h x hx)
  have hsl (p : ℝ) : ∑ i ∈ s, w i * slope (c i) (r i) p = a := by
    have hder : HasDerivAt (fun p => ∑ i ∈ s, w i * tailLog (c i) (r i) p)
        (∑ i ∈ s, w i * slope (c i) (r i) p) p := by
      apply HasDerivAt.fun_sum
      intro i h
      exact (deriv_tail (hc i h) (hr i h)).const_mul (w i)
    rw [hall] at hder
    exact hder.unique (by simpa using ((hasDerivAt_id' p).const_mul a).add_const b)
  have ha : Tendsto (fun n : ℕ => ∑ i ∈ s, w i * slope (c i) (r i) n) atTop
      (𝓝 (∑ i ∈ s, w i * (0 : ℝ))) :=
    tendsto_finsetSum _ (fun i h => (slope_limit (hr i h) (hl i h)).const_mul _)
  simp only [hsl,mul_zero,Finset.sum_const_zero] at ha
  have ha0 : a = 0 := tendsto_nhds_unique tendsto_const_nhds ha
  obtain ⟨d, hd, hm⟩ := s.exists_max_image r hs
  have ht (i) (h : i ∈ s) :
      Tendsto (fun n : ℕ => slope (c i) (r i) n / r d ^ n) atTop
        (𝓝 (if i = d then c d * Real.log (r d) else (0:ℝ))) := by
    by_cases h' : i = d
    · subst i
      rw [if_pos rfl]
      simpa only [mul_one] using slope_scaled (c := c d) (hr d hd) (hl d hd)
        (hr d hd) (l := 1) (by simpa only [div_self (hr d hd).ne',one_pow]
          using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
    · rw [if_neg h']
      have lt := lt_of_le_of_ne (hm i h) (fun he => h' (hi h hd he))
      simpa only [mul_zero] using slope_scaled (c:=c i) (hr i h) (hl i h)
        (hr d hd) (tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (hr i h).le (hr d hd).le) ((div_lt_one (hr d hd)).mpr lt))
  have he : Tendsto (fun n : ℕ => ∑ i ∈ s, w i * (slope (c i) (r i) n / r d ^ n)) atTop
      (𝓝 (∑ i ∈ s, w i * (if i = d then c d * Real.log (r d) else 0))) :=
    tendsto_finsetSum _ (fun i h => (ht i h).const_mul _)
  simp only [←mul_div_assoc, ←Finset.sum_div,hsl,ha0,zero_div,mul_ite,mul_zero,
    Finset.sum_ite_eq',hd,ite_true] at he
  have hc' : 0 = w d * (c d * Real.log (r d)) :=
    tendsto_nhds_unique tendsto_const_nhds he
  exact (mul_ne_zero (hw d hd) (mul_ne_zero (hc d hd).ne'
    (Real.log_neg (hr d hd) (hl d hd)).ne)) hc'.symm

end Signed
end

/-! # Explicit price and signature for the antisymmetric test states -/

open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {d : ℕ} {p q : ℝ}

lemma anti_hs (d : ℕ) : hs (anti (Fin d)) = rD d := by
  rw [hs,anti_h.eq,anti_sq,anti_rank]

lemma marginal_alpha (hd : 2 ≤ d) :
    marginal (alpha d) = (vol (Fin d))⁻¹ • 1 := by
  have hI : marginal (1 : Op (Dim d)) = (d:ℝ) • (1 : Op (Fin d)) := by
    ext i j
    by_cases h : i = j <;> simp [marginal, Matrix.one_apply, h, Complex.real_smul]
  have hS : marginal (sw (Fin d)) = (1 : Op (Fin d)) := by
    ext i j
    simp [marginal,sw,pm,Matrix.one_apply,Prod.ext_iff,ite_and,eq_comm]
  have hlin : marginal (alpha d) =
      ((rD d)⁻¹ * (1/2:ℝ)) • (marginal (1 : Op (Dim d)) - marginal (sw (Fin d))) := by
    rw [alpha,anti,smul_smul]
    ext i j
    simp only [marginal,of_apply,Matrix.smul_apply,Matrix.sub_apply,Finset.sum_sub_distrib,
      ← Finset.smul_sum]
  have hv : vol (Fin d) = (d:ℝ) := by simp [vol]
  have hd1 : 0 < (d:ℝ) - 1 := lt_of_lt_of_le zero_lt_one (dims hd).2
  have hd2 := (dims hd).1
  have hc : ((rD d)⁻¹ * (1/2:ℝ)) * ((d:ℝ) - 1) = (d:ℝ)⁻¹ := by
    unfold rD
    field_simp
  rw [hlin,hI,hS,hv,←hc, mul_smul _ ((d:ℝ)-1), sub_smul,one_smul]

lemma rightMarg_alpha (hd : 2 ≤ d) :
    rightMarg (alpha d) = (vol (Fin d))⁻¹ • 1 := by
  rw [← marginal_alpha hd]
  ext i j
  simp only [rightMarg,marginal,of_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp [alpha,anti,Matrix.one_apply,sw,pm,Prod.ext_iff,and_comm]

def certOmega (hd : 2 ≤ d) (hpq : p.HolderConjugate q) (hp : p ≤ 2) :
    Certificate (omega d) p q where
  H := anti (Fin d)
  T := effect d p
  src := u d ^ p * M d p
  dual := z d p ^ q * M d p
  volA := by simpa [vol] using (dims hd).1
  volB := by simpa [vol] using (dims hd).1
  anc := by rw [anti_hs]; exact rD_pos hd
  srcPos := mul_pos (Real.rpow_pos_of_pos (u_pos hd) _) (m_pos hd p)
  dualPos := mul_pos (Real.rpow_pos_of_pos (z_pos hd p) _) (m_pos hd p)
  normalized := omega_norm hd
  keep := by rw [omega,Matrix.smul_mul,anti_sq]
  cap := by
    rw [omega_right hd,alpha,anti_hs]
    exact scale_by (inv_nonneg.mpr (rD_pos hd).le) anti_le
  left := by rw [omega_purifies hd]; exact marginal_alpha hd
  right := by rw [omega_purifies hd]; exact rightMarg_alpha hd
  tpos := effect_pos hd hp
  tle := effect_le hd p
  test := effect_fixes hd p
  sMom := by rw [omega_purifies hd]; exact alpha_moment hd p
  tMom := effect_moment hd hpq
  matchNorm := (norming_effect hd hpq hp).2.2.2.2.2

lemma price_omega (hd : 2 ≤ d) (hpq : p.HolderConjugate q) (hp : p ≤ 2) :
    (certOmega hd hpq hp).weight =
      (1/2:ℝ) * ((d:ℝ)*d) ^ q⁻¹ * (M d p) ^ p⁻¹ := by
  have h := (dims hd).1
  have h1 : 0 < (d:ℝ)-1 := lt_of_lt_of_le zero_lt_one (dims hd).2
  have e : rD d * u d = 1/2 := by
    rw [rD,u]; field_simp
  simp only [Certificate.weight,certOmega,anti_hs,vol,Fintype.card_fin]
  rw [Real.mul_rpow (Real.rpow_nonneg (u_pos hd).le _) (m_pos hd p).le,
    ← Real.rpow_mul (u_pos hd).le, mul_inv_cancel₀ hpq.ne_zero, Real.rpow_one,←e]
  ring

def alphaSlope (d : ℕ) :=
  Real.log (1/2) + Real.log ((d:ℝ)*d) + Real.log ((d:ℝ)-1)
def alphaOffset (d : ℕ) := -Real.log ((d:ℝ)*d)
def alphaTail (d : ℕ) := tailLog ((d:ℝ)^2-1) ((d:ℝ)-1)⁻¹

lemma price_signature (hd : 2 ≤ d) (hpq : p.HolderConjugate q) (hp : p ≤ 2) :
    p * Real.log (certOmega hd hpq hp).weight =
    alphaSlope d * p + alphaOffset d + alphaTail d p := by
  have h := (dims hd).1
  have h1 : 0 < (d:ℝ)-1 := lt_of_lt_of_le zero_lt_one (dims hd).2
  have hc : 0 < (d:ℝ)^2-1 := by nlinarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  have hm : M d p = ((d:ℝ)-1) ^ p * (1 + ((d:ℝ)^2-1) * (((d:ℝ)-1)⁻¹) ^ p) := by
    unfold M
    rw [Real.inv_rpow h1.le]
    have h2 := (Real.rpow_pos_of_pos h1 p).ne'
    field_simp
    ring
  have hpq' : p * q⁻¹ = p - 1 := by
    rw [←hpq.one_sub_inv,mul_sub,mul_one,
      mul_inv_cancel₀ hpq.ne_zero]
  rw [price_omega hd hpq hp,
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos (m_pos hd p) _).ne',
    Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow (mul_pos h h),Real.log_rpow (m_pos hd p),
    hm,Real.log_mul (Real.rpow_pos_of_pos h1 p).ne' (by positivity),Real.log_rpow h1]
  unfold alphaSlope alphaOffset alphaTail tailLog
  rw [mul_add, mul_add, ←mul_assoc p q⁻¹,hpq', ←mul_assoc p p⁻¹,
      mul_inv_cancel₀ hpq.ne_zero]
  ring

end Signed
end


/-! # The optimized one-shot price bound, with arbitrary independent assistance -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed
namespace Certificate

variable {A B C F G E : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype F] [Fintype G] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [DecidableEq F] [DecidableEq G] [DecidableEq E]
  {X : Mat (A × B) C} {Y : Mat (F × G) E} {p q : ℝ}

lemma dual_eq (S : Certificate X p q) : S.dual ^ q⁻¹ = (S.src ^ p⁻¹)⁻¹ := by
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos S.srcPos p⁻¹).ne'
  rw [S.matchNorm, mul_inv_cancel₀ (Real.rpow_pos_of_pos S.srcPos _).ne']

lemma price_bound (S : Certificate X p q) (T : Certificate Y p q)
    (hpq : p.HolderConjugate q) {k : ℝ} (hk : 0 < k) :
    FidelityBound X Y (4 / k + 2 * (k*k)^q⁻¹ * (S.weight / T.weight)) := by
  intro J _ R W L h
  have ha := S.volA
  have hb := S.volB
  have hf := T.volA
  have hg := T.volB
  have hanc := S.anc
  have hy := T.anc
  let t := k / vol F
  let u := k / vol G
  have ht := div_pos hk hf
  have hu := div_pos hk hg
  have h1 := finite_bound h T.flat (inv_nonneg.mpr hf.le) (inv_nonneg.mpr hg.le)
    ht hu S.keep S.normalized (inv_nonneg.mpr hy.le) T.cap T.tpos T.tle T.test hpq S.sMom T.tMom
  rw [amp_sq] at h1
  refine h1.trans (le_of_eq ?_)
  have hh : ((Fintype.card (A × B)):ℝ) = vol A * vol B := by
    simp [vol,Fintype.card_prod]
  have hk' : 2 * ((vol F)⁻¹ / (k / vol F) + (vol G)⁻¹ / (k / vol G)) = 4 / k := by
    field_simp
    ring
  rw [hh,hk', div_mul_div_comm,
    Real.mul_rpow hanc.le S.srcPos.le,Real.mul_rpow (by positivity) T.dualPos.le,
    Real.mul_rpow (by positivity) (mul_pos hanc (mul_pos ha hb)).le,
    Real.mul_rpow hanc.le (mul_pos ha hb).le,
    Real.div_rpow (mul_pos hk hk).le (mul_pos hf hg).le,T.dual_eq]
  congr 1
  unfold weight
  have split : hs S.H ^ p⁻¹ * hs S.H ^ q⁻¹ = hs S.H := by
    rw [←Real.rpow_add hanc,hpq.inv_add_inv_eq_one,Real.rpow_one]
  conv_rhs => rw [←split]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

def beta (q : ℝ) := (1 + 2 * q⁻¹)⁻¹

lemma optimized_bound (S : Certificate X p q) (T : Certificate Y p q)
    (hpq : p.HolderConjugate q) :
    FidelityBound X Y (6 * (S.weight / T.weight)^beta q) := by
  let r := S.weight / T.weight
  have hr : 0 < r := div_pos S.weight_pos T.weight_pos
  have hb : 0 < 1 + 2 * q⁻¹ := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by norm_num) hpq.symm.inv_nonneg)
  have hk := Real.rpow_pos_of_pos hr (-beta q)
  have h1 : 4 / r ^ (-beta q) = 4 * r ^ beta q := by
    rw [Real.rpow_neg hr.le, div_inv_eq_mul]
  have h2 : (r ^ (-beta q) * r ^ (-beta q)) ^ q⁻¹ * r = r ^ beta q := by
    rw [←Real.rpow_add hr, ←Real.rpow_mul hr.le, ←Real.rpow_add_one hr.ne']
    congr 1
    unfold beta
    linarith only [mul_inv_cancel₀ hb.ne']
  convert price_bound S T hpq hk using 1
  change 6 * r ^ beta q = 4 / r ^ (-beta q) +
    2 * (r ^ (-beta q) * r ^ (-beta q)) ^ q⁻¹ * r
  rw [h1, mul_assoc 2, h2]
  ring

theorem assisted_price (S : Certificate X p q) (T : Certificate Y p q)
    (hpq : p.HolderConjugate q) (D : ℝ) :
    AssistedBound X Y D (D * (6 * (S.weight / T.weight)^beta q)) :=
  (optimized_bound S T hpq).assisted
    (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (div_pos S.weight_pos T.weight_pos) _).le) D

end Certificate
end Signed
end

/-! # Explicit Bell and GHZ certificates on all placements -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  {p q : ℝ} {d : ℕ}

lemma hs_one (U : Type) [Fintype U] [DecidableEq U] : hs (1 : Op U) = vol U := by
  rw [hs,conjTranspose_one,Matrix.mul_one,tr_one]; rfl

def normalize (V : Mat (A × B) C) := Real.sqrt (vol C)⁻¹ • V

lemma normalized_outer (V : Mat (A × B) C) :
    normalize V * (normalize V)ᴴ = (vol C)⁻¹ • (V * Vᴴ) := by
  have hv : 0 ≤ vol C := by simp [vol]
  rw [normalize,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,←pow_two,Real.sq_sqrt (inv_nonneg.mpr hv)]

lemma normalized_inner (V : Mat (A × B) C) :
    (normalize V)ᴴ * normalize V = (vol C)⁻¹ • (Vᴴ * V) := by
  have hv : 0 ≤ vol C := by simp [vol]
  rw [normalize,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,←pow_two,Real.sq_sqrt (inv_nonneg.mpr hv)]

lemma projector_moment {T : Op A} (h : T.PosSemidef) (h2 : T*T = T)
    (x : ℝ) (hx : 0 ≤ x) (hp : 0 < p) :
    HasMoment (x • T) p (x ^ p * tr T) := by
  simpa only [abs_zero,Real.zero_rpow hp.ne',abs_of_nonneg hx, zero_smul,zero_add,zero_mul]
    using hasMoment_two h h2 0 x p

def diagCert (V : Mat (A × B) C) (hpq : p.HolderConjugate q)
    (ha : 0 < vol A) (hb : 0 < vol B) (hc : 0 < vol C)
    (hi : Vᴴ * V = 1) (hp : pt (V * Vᴴ) = V * Vᴴ)
    (hl : marginal ((vol C)⁻¹ • (V * Vᴴ)) = (vol A)⁻¹ • 1)
    (hr : rightMarg ((vol C)⁻¹ • (V * Vᴴ)) = (vol B)⁻¹ • 1) :
    Certificate (normalize V) p q := by
  have h2 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    rw [←Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ V, hi, Matrix.mul_one]
  have hT := posSemidef_self_mul_conjTranspose V
  have hv : tr (V * Vᴴ) = vol C := by rw [tr_comm,hi,tr_one]; rfl
  refine ⟨1, V * Vᴴ, (vol C)⁻¹ ^ p * vol C, vol C, ha,hb,?_,?_,hc,?_,?_,?_,?_,?_,
    hT,hproj_le hT.isHermitian h2,?_,?_,?_,?_⟩
  · rwa [hs_one]
  · positivity
  · rw [hs,normalized_outer,tr_smul,hv,inv_mul_cancel₀ hc.ne']
  · rw [Matrix.mul_one]
  · rw [normalized_inner,hi,hs_one]
  · rwa [normalized_outer]
  · rwa [normalized_outer]
  · rw [normalize,Matrix.mul_smul,Matrix.mul_assoc,hi,Matrix.mul_one]
  · rw [normalized_outer,pt_smul,hp]
    simpa only [hv] using projector_moment hT h2 _ (inv_nonneg.mpr hc.le) hpq.pos
  · rw [hp,←hv]
    simpa only [one_smul,Real.one_rpow,one_mul] using
      projector_moment hT h2 1 zero_le_one hpq.symm.pos
  · rw [Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hc.le) _) hc.le,
      ←Real.rpow_mul (inv_nonneg.mpr hc.le),mul_inv_cancel₀ hpq.ne_zero, Real.rpow_one,
      mul_assoc, ←Real.rpow_add hc,hpq.inv_add_inv_eq_one,Real.rpow_one,inv_mul_cancel₀ hc.ne']

lemma diag_weight (V : Mat (A × B) C) (hpq : p.HolderConjugate q)
    (ha : 0 < vol A) (hb : 0 < vol B) (hc : 0 < vol C)
    (hi : Vᴴ * V = 1) (hp : pt (V * Vᴴ) = V * Vᴴ)
    (hl : marginal ((vol C)⁻¹ • (V * Vᴴ)) = (vol A)⁻¹ • 1)
    (hr : rightMarg ((vol C)⁻¹ • (V * Vᴴ)) = (vol B)⁻¹ • 1) :
    (diagCert V hpq ha hb hc hi hp hl hr).weight =
    (vol A * vol B)^q⁻¹ * (vol C)^p⁻¹ := by
  simp only [Certificate.weight,diagCert,hs_one]
  rw [Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hc.le) _) hc.le,
      ←Real.rpow_mul (inv_nonneg.mpr hc.le),mul_inv_cancel₀ hpq.ne_zero,Real.rpow_one,
      mul_mul_mul_comm,mul_inv_cancel₀ hc.ne',one_mul]

def GH (d : ℕ) : Mat (Dim d) (Fin d) :=
  Matrix.of fun p i => if p = (i,i) then 1 else 0

def AC (d : ℕ) : Mat (Fin d × Unit) (Fin d) :=
  Matrix.of fun p i => if p.1 = i then 1 else 0

def BC (d : ℕ) : Mat (Unit × Fin d) (Fin d) :=
  Matrix.of fun p i => if p.2 = i then 1 else 0

def AB (d : ℕ) : Mat (Dim d) Unit :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

lemma vol_fin (d : ℕ) : vol (Fin d) = d := by simp [vol]
lemma vol_unit : vol Unit = 1 := by simp [vol]

lemma fin_pos (hd : 0 < d) : 0 < vol (Fin d) := by rw [vol_fin]; positivity

lemma ac_iso (d : ℕ) : (AC d)ᴴ * AC d = 1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [ AC,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  simp [h, Ne.symm h,  AC,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
lemma bc_iso (d : ℕ) : (BC d)ᴴ * BC d = 1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [ BC,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  simp [h, Ne.symm h,  BC,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
lemma gh_iso (d : ℕ) : (GH d)ᴴ * GH d = 1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [ GH,Matrix.mul_apply,Matrix.one_apply]
  simp [h, Ne.symm h,  GH,Matrix.mul_apply,Matrix.one_apply]
lemma ac_outer (d : ℕ) : AC d * (AC d)ᴴ = 1 := by
  ext ⟨i,_⟩ ⟨j,_⟩
  simp [AC,Matrix.mul_apply,Matrix.one_apply]
lemma bc_outer (d : ℕ) : BC d * (BC d)ᴴ = 1 := by
  ext ⟨_,i⟩ ⟨_,j⟩
  simp [BC,Matrix.mul_apply,Matrix.one_apply]
lemma gh_outer (d : ℕ) (i j k l : Fin d) :
    (GH d * (GH d)ᴴ) (i,j) (k,l) = if i=j ∧ j=k ∧ k=l then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp [GH,Matrix.mul_apply,Prod.ext_iff,ite_and,eq_comm]
    split_ifs <;> grind
  · simp [GH,Matrix.mul_apply,Prod.ext_iff,ite_and,h,Ne.symm h]
lemma gh_pt (d : ℕ) : pt (GH d * (GH d)ᴴ) = GH d * (GH d)ᴴ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [pt,of_apply,gh_outer]
  split_ifs <;> simp_all

lemma marginal_I (x : ℝ) :
    marginal (x • (1 : Op (A × B))) = (x * vol B) • 1 := by
  ext i j
  by_cases h : i=j <;> simp [marginal,Matrix.one_apply,h,Complex.real_smul,vol,mul_comm]
lemma rightMarg_I (x : ℝ) :
    rightMarg (x • (1 : Op (A × B))) = (x * vol A) • 1 := by
  ext i j
  by_cases h : i=j <;> simp [rightMarg,Matrix.one_apply,h,Complex.real_smul,vol,mul_comm]

def certAC (hd : 0 < d) (hpq : p.HolderConjugate q) :
    Certificate (normalize (AC d)) p q :=
  diagCert (AC d) hpq (fin_pos hd) (by rw [vol_unit]; norm_num) (fin_pos hd)
    (ac_iso d) (by rw [ac_outer,pt_one])
    (by rw [ac_outer,marginal_I,vol_unit,mul_one])
    (by rw [ac_outer,rightMarg_I,inv_mul_cancel₀ (fin_pos hd).ne',vol_unit,inv_one])

def certBC (hd : 0 < d) (hpq : p.HolderConjugate q) :
    Certificate (normalize (BC d)) p q :=
  diagCert (BC d) hpq (by rw [vol_unit]; norm_num) (fin_pos hd) (fin_pos hd)
    (bc_iso d) (by rw [bc_outer,pt_one])
    (by rw [bc_outer,marginal_I,inv_mul_cancel₀ (fin_pos hd).ne',vol_unit,inv_one])
    (by rw [bc_outer,rightMarg_I,vol_unit,mul_one])

def certGH (hd : 0 < d) (hpq : p.HolderConjugate q) :
    Certificate (normalize (GH d)) p q :=
  diagCert (GH d) hpq (fin_pos hd) (fin_pos hd) (fin_pos hd)
    (gh_iso d) (gh_pt d)
    (by
       ext i j
       by_cases h : i=j
       · subst j; simp [marginal, Matrix.one_apply,gh_outer,ite_and,eq_comm]
       · simp [marginal,Matrix.one_apply,gh_outer,ite_and,h, Ne.symm h])
    (by
       ext i j
       by_cases h : i=j
       · subst j; simp [rightMarg, Matrix.one_apply,gh_outer,ite_and,eq_comm]
       · simp [rightMarg,Matrix.one_apply,gh_outer,ite_and,h, Ne.symm h])

lemma ac_weight (hd : 0 < d) (hpq : p.HolderConjugate q) :
    (certAC hd hpq).weight = d := by
  rw [certAC,diag_weight,vol_unit,mul_one,←Real.rpow_add (fin_pos hd),
    hpq.symm.inv_add_inv_eq_one,Real.rpow_one,vol_fin]

lemma bc_weight (hd : 0 < d) (hpq : p.HolderConjugate q) :
    (certBC hd hpq).weight = d := by
  rw [certBC,diag_weight,vol_unit,one_mul,←Real.rpow_add (fin_pos hd),
    hpq.symm.inv_add_inv_eq_one,Real.rpow_one,vol_fin]

lemma gh_weight (hd : 0 < d) (hpq : p.HolderConjugate q) :
    (certGH hd hpq).weight = (d:ℝ) ^ (2-p⁻¹) := by
  rw [certGH,diag_weight,Real.mul_rpow (fin_pos hd).le (fin_pos hd).le,
    ← Real.rpow_add (fin_pos hd),← Real.rpow_add (fin_pos hd),vol_fin]
  congr 1
  linarith only [hpq.inv_add_inv_eq_one]

end Signed
end

/-! # Explicit Bell and GHZ certificates on all placements -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  {p q : ℝ} {d : ℕ}


def bell (d : ℕ) := Real.sqrt (d:ℝ)⁻¹ • AB d

lemma bell_outer (d : ℕ) : bell d * (bell d)ᴴ = proj d := by
  rw [bell,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,←pow_two,Real.sq_sqrt (by positivity),proj]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [AB,Matrix.mul_apply,pt,sw,pm,Prod.ext_iff,eq_comm,ite_and]

lemma bell_inner (hd : 2 ≤ d) : (bell d)ᴴ * bell d = 1 := by
  have hv : (AB d)ᴴ * AB d = (d:ℝ) • (1 : Op Unit) := by
    ext i j
    simp [AB,Matrix.mul_apply,Fintype.sum_prod_type,Complex.real_smul]
  rw [bell,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,←pow_two,Real.sq_sqrt (by positivity),hv,smul_smul,
      inv_mul_cancel₀ (dims hd).1.ne',one_smul]

lemma proj_swap_moment (d : ℕ) (p : ℝ) :
    HasMoment (pt (proj d)) p (((d:ℝ)⁻¹)^p * ((d:ℝ)*d)) := by
  have hs : pt (proj d) =
      (d:ℝ)⁻¹ • ((1 : Op (Dim d)) - anti (Fin d)) + (-(d:ℝ)⁻¹) • anti (Fin d) := by
    change (d:ℝ)⁻¹ • sw (Fin d) = _
    rw [anti]
    module
  have h := hasMoment_two (P:=anti (Fin d)) anti_pos anti_sq (d:ℝ)⁻¹ (-(d:ℝ)⁻¹) p
  rw [hs]
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹),←mul_add,tr_sub,
    sub_add_cancel,tr_one,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
  exact h

lemma bell_left (d : ℕ) : marginal (proj d) = (vol (Fin d))⁻¹ • 1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [marginal,proj,pt,sw,pm,Prod.ext_iff,vol,eq_comm]
  · simp [marginal,proj,pt,sw,pm,Prod.ext_iff,vol,Matrix.one_apply,ite_and,h,Ne.symm h]

lemma bell_right (d : ℕ) : rightMarg (proj d) = (vol (Fin d))⁻¹ • 1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [rightMarg,proj,pt,sw,pm,Prod.ext_iff,vol,eq_comm]
  · simp [rightMarg,proj,pt,sw,pm,Prod.ext_iff,vol,Matrix.one_apply,ite_and,h,Ne.symm h]

lemma bell_mnorm (hd : 2 ≤ d) (hpq : p.HolderConjugate q) :
    (((d:ℝ)⁻¹)^p * ((d:ℝ)*d))^p⁻¹ *
      (((d:ℝ)⁻¹)^q * ((d:ℝ)*d))^q⁻¹ = 1 := by
  have h := (dims hd).1
  rw [Real.mul_rpow (by positivity : 0 ≤ ((d:ℝ)⁻¹)^p) (mul_pos h h).le, Real.mul_rpow (by positivity : 0 ≤ ((d:ℝ)⁻¹)^q) (mul_pos h h).le,
    ← Real.rpow_mul (by positivity : 0 ≤ (d:ℝ)⁻¹),
    ← Real.rpow_mul (by positivity : 0 ≤ (d:ℝ)⁻¹),
    mul_inv_cancel₀ hpq.ne_zero, mul_inv_cancel₀ hpq.symm.ne_zero,Real.rpow_one,
    mul_mul_mul_comm,←Real.rpow_add (mul_pos h h),hpq.inv_add_inv_eq_one,Real.rpow_one]
  field_simp

def certAB (hd : 2 ≤ d) (hpq : p.HolderConjugate q) : Certificate (bell d) p q where
  H := 1
  T := proj d
  src := ((d:ℝ)⁻¹)^p * ((d:ℝ)*d)
  dual := ((d:ℝ)⁻¹)^q * ((d:ℝ)*d)
  volA := fin_pos (by omega)
  volB := fin_pos (by omega)
  anc := by rw [hs_one,vol_unit]; norm_num
  srcPos := by have h := (dims hd).1; positivity
  dualPos := by have h := (dims hd).1; positivity
  normalized := by rw [hs,bell_outer,proj_trace hd]
  keep := by rw [Matrix.mul_one]
  cap := by rw [bell_inner hd,hs_one,vol_unit,inv_one,one_smul]
  left := by rw [bell_outer,bell_left]
  right := by rw [bell_outer,bell_right]
  tpos := proj_pos d
  tle := hproj_le (proj_pos d).isHermitian (proj_sq hd)
  test := by rw [← bell_outer,Matrix.mul_assoc,bell_inner hd, Matrix.mul_one]
  sMom := by rw [bell_outer]; exact proj_swap_moment d p
  tMom := proj_swap_moment d q
  matchNorm := bell_mnorm hd hpq

lemma ab_weight (hd : 2 ≤ d) (hpq : p.HolderConjugate q) :
    (certAB hd hpq).weight = d := by
  have h := (dims hd).1
  simp only [Certificate.weight,certAB,hs_one,vol_unit,vol_fin,one_mul]
  rw [Real.mul_rpow (by positivity : 0 ≤ ((d:ℝ)⁻¹)^p) (mul_pos h h).le,
      ← Real.rpow_mul (by positivity : 0 ≤ (d:ℝ)⁻¹),
      mul_inv_cancel₀ hpq.ne_zero,Real.rpow_one,
      mul_left_comm,←Real.rpow_add (mul_pos h h),
      hpq.symm.inv_add_inv_eq_one,Real.rpow_one,←mul_assoc,inv_mul_cancel₀ h.ne',one_mul]


end Signed
end

/-! # Dimension obstruction from calibrated prices -/
noncomputable section
namespace Signed

variable {I K : Type} [Fintype I] [Fintype K]

lemma alphaTail_injective {d : I → ℕ} (hd : Function.Injective d) :
    Function.Injective (fun i => ((d i : ℝ)-1)⁻¹) := by
  intro i j h
  apply hd
  have h' : (d i:ℝ) = d j := sub_left_inj.mp (inv_injective h)
  exact_mod_cast h'

/-- With one arbitrary price function per catalogue state (and unrestricted
   affine changes for GHZ and pair currencies) at most as many distinct
   antisymmetric certificates can be represented as there are catalogue labels. -/
theorem signature_rank (d : I → ℕ) (hd : ∀ i, 3 ≤ d i) (hi : Function.Injective d)
    (V : I → K → ℝ) (G : K → ℝ → ℝ) (a b : I → ℝ)
    (he : ∀ p ∈ Set.Ioo (1:ℝ) 2, ∀ i, alphaTail (d i) p =
      a i * p + b i + ∑ k, V i k * G k p) :
    Fintype.card I ≤ Fintype.card K := by
  classical
  have hLI : LinearIndependent ℝ V := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    by_contra hw0
    let s := Finset.univ.filter (fun j => w j ≠ 0)
    have hs : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩⟩
    have hs' : ∀ i ∈ s, w i ≠ 0 := fun i hi => (Finset.mem_filter.mp hi).2
    have hd' (j) : (3:ℝ) ≤ d j := by exact_mod_cast hd j
    apply tailLog_independent s hs (fun j => (d j:ℝ)^2-1) (fun j => ((d j:ℝ)-1)⁻¹) w
      (fun j _ => by nlinarith [hd' j])
      (fun j _ => inv_pos.mpr (by linarith [hd' j]))
      (fun j _ => inv_lt_one_of_one_lt₀ (by linarith [hd' j]))
      (alphaTail_injective hi).injOn hs' (∑ j ∈ s, w j * a j) (∑ j ∈ s, w j * b j)
    intro p hp
    have hz (k : K) : ∑ j ∈ s, w j * V j k = 0 := by
      have hh := congrFun hw k
      change (∑ i, w i • V i) k = (0 : K → ℝ) k at hh
      rw [Finset.sum_apply] at hh
      refine Eq.trans ?_ hh
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j hj hj'
      have h : w j = 0 := by
        by_contra h
        exact hj' (Finset.mem_filter.mpr ⟨hj,h⟩)
      simp [h]
    change ∑ j ∈ s, w j * alphaTail (d j) p = _
    simp only [he p hp, mul_add, Finset.sum_add_distrib, ←mul_assoc, Finset.mul_sum,
      ←Finset.sum_mul]
    have h : ∑ j ∈ s, ∑ k, w j * V j k * G k p = 0 := by
      rw [Finset.sum_comm]
      simp only [←Finset.sum_mul,hz,zero_mul,Finset.sum_const_zero]
    rw [h,add_zero]
  simpa only [Module.finrank_pi] using hLI.fintype_card_le_finrank

theorem calibrated_rank (d : I → ℕ) (hd : ∀ i, 3 ≤ d i) (hi : Function.Injective d)
    (V : I → K → ℝ) (G : K → ℝ → ℝ) (a b : I → ℝ)
    (he : ∀ (p q : ℝ) (hpq : p.HolderConjugate q) (hp : p ≤ 2), ∀ i,
      p * Real.log (certOmega (le_trans (by norm_num : 2 ≤ 3) (hd i)) hpq hp).weight =
        a i * p + b i + ∑ k, V i k * G k p) :
    Fintype.card I ≤ Fintype.card K := by
  refine signature_rank d hd hi V G (fun i => a i - alphaSlope (d i))
    (fun i => b i - alphaOffset (d i)) ?_
  intro p hp i
  have h := he p _ (Real.HolderConjugate.conjExponent hp.1) hp.2.le i
  rw [price_signature] at h
  linarith only [h]

end Signed
end
