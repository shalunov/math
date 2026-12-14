module
public import Solution
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! # The antisymmetric partial-transpose norming effect

This development works directly with a finite orthogonal resolution of
each Hermitian matrix. A certificate computes its Schatten moment with
algebraic multiplicities, including zero eigenspaces; no norm estimate
is substituted for the moment.
-/

open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {U : Type} [Fintype U] [DecidableEq U]

def HasMoment (R : Op U) (p μ : ℝ) : Prop :=
  ∃ (I : Type) (_fi : Fintype I) (P : I → Op U) (x : I → ℝ),
      (∀ i, (P i).PosSemidef) ∧
      (∀ i, P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      (∑ i, P i) = 1 ∧
      (∑ i, x i • P i) = R ∧
      (∑ i, |x i| ^ p * tr (P i)) = μ

lemma hasMoment_two {P : Op U} (hp : P.PosSemidef) (hp2 : P * P = P)
    (x y p : ℝ) :
    HasMoment (x • (1-P) + y • P) p (|x| ^ p * tr (1-P) + |y| ^ p * tr P) := by
  refine ⟨Bool, inferInstance, (fun b => if b then 1-P else P),
    (fun b => if b then x else y), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact hp
    · exact Matrix.le_iff.mp (hproj_le hp.isHermitian hp2)
  · intro i
    cases i
    · exact hp2
    · simp [Matrix.mul_sub, Matrix.sub_mul, hp2]
  · intro i j h
    cases i <;> cases j <;> simp_all [Matrix.mul_sub, Matrix.sub_mul]
  · simp
  · simp
  · simp

def proj (d : ℕ) : Op (Dim d) := (d:ℝ)⁻¹ • pt (sw (Fin d))

lemma proj_pos (d : ℕ) : (proj d).PosSemidef :=
  pt_swap_pos.smul (by positivity)

lemma proj_trace {d : ℕ} (hd : 2 ≤ d) : tr (proj d) = 1 := by
  have h : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [proj, tr_smul, pt_trace_eq, sw_tr, Fintype.card_fin, inv_mul_cancel₀ h.ne']

lemma proj_sq {d : ℕ} (hd : 2 ≤ d) : proj d * proj d = proj d := by
  have h : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let v : Dim d → ℂ := fun x => if x.1 = x.2 then 1 else 0
  have hpt : pt (sw (Fin d)) = MREGS.pure v := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [v,pt,sw,pm,MREGS.pure,vecMulVec_apply,Prod.ext_iff,eq_comm,ite_and]
  have hv : star v ⬝ᵥ v = (d:ℂ) := by
    simp [dotProduct, v, Fintype.sum_prod_type]
  have hs : MREGS.pure v * MREGS.pure v = (d:ℝ) • MREGS.pure v := by
    rw [MREGS.pure,vecMulVec_mul_vecMulVec,hv]
    ext a b
    simp [vecMulVec_apply,Complex.real_smul,mul_left_comm]
  rw [proj,hpt,Matrix.smul_mul,Matrix.mul_smul,hs,
    smul_smul (d:ℝ)⁻¹ (d:ℝ),inv_mul_cancel₀ h.ne',one_smul]

def u (d : ℕ) := ((d:ℝ) * (d - 1))⁻¹
def r (d : ℕ) (p : ℝ) := ((d:ℝ) - 1) ^ (p - 1)
def tau (d : ℕ) (p : ℝ) := (1 + r d p) / d
def z (d : ℕ) (p : ℝ) := (1 + tau d p)⁻¹
def effect (d : ℕ) (p : ℝ) : Op (Dim d) :=
  z d p • (1 - tau d p • sw (Fin d))

variable {d : ℕ} {p q : ℝ}

lemma dims (hd : 2 ≤ d) : 0 < (d:ℝ) ∧ 1 ≤ (d:ℝ) - 1 := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  constructor <;> linarith

lemma u_pos (hd : 2 ≤ d) : 0 < u d :=
  inv_pos.mpr (mul_pos (dims hd).1 (lt_of_lt_of_le zero_lt_one (dims hd).2))

lemma r_pos (hd : 2 ≤ d) (p : ℝ) : 0 < r d p :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (dims hd).2) _

lemma tau_pos (hd : 2 ≤ d) (p : ℝ) : 0 < tau d p :=
  div_pos (add_pos zero_lt_one (r_pos hd p)) (dims hd).1

lemma tau_le (hd : 2 ≤ d) (hp : p ≤ 2) : tau d p ≤ 1 := by
  apply (div_le_one (dims hd).1).mpr
  have h : r d p ≤ (d:ℝ)-1 := by
    simpa [r] using Real.rpow_le_rpow_of_exponent_le (dims hd).2
      (show p - 1 ≤ 1 by linarith)
  linarith

lemma z_pos (hd : 2 ≤ d) (p : ℝ) : 0 < z d p :=
  inv_pos.mpr (add_pos zero_lt_one (tau_pos hd p))

lemma norm_z (hd : 2 ≤ d) (p : ℝ) : z d p * (1 + tau d p) = 1 :=
  inv_mul_cancel₀ (add_pos zero_lt_one (tau_pos hd p)).ne'

lemma effect_pos (hd : 2 ≤ d) (hp : p ≤ 2) : (effect d p).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (z_pos hd p).le
  rw [show (1 : Op (Dim d)) - tau d p • sw (Fin d) =
      (1 - tau d p) • (1 : Op (Dim d)) + (2 * tau d p) • anti (Fin d) by
        rw [anti]; module]
  exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (tau_le hd hp))).add
    (anti_pos.smul (mul_nonneg (by norm_num) (tau_pos hd p).le))

lemma effect_le (hd : 2 ≤ d) (p : ℝ) : effect d p ≤ 1 := by
  apply Matrix.le_iff.mpr
  have ht : (1 : Op (Dim d)) - effect d p =
     (z d p * tau d p) • (1 + sw (Fin d)) := by
    rw [effect]
    calc
      _ = (z d p * (1 + tau d p)) • (1 : Op (Dim d)) -
            z d p • (1 - tau d p • sw (Fin d)) := by rw [norm_z hd,one_smul]
      _ = _ := by module
  rw [ht]
  exact sep_plus_swap.psd.smul (mul_nonneg (z_pos hd p).le (tau_pos hd p).le)

lemma effect_fixes (hd : 2 ≤ d) (p : ℝ) : effect d p * omega d = omega d := by
  rw [effect,omega,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul,sw_anti]
  have h : anti (Fin d) - tau d p • -anti (Fin d) =
      (1 + tau d p) • anti (Fin d) := by module
  rw [h,smul_smul (z d p),norm_z hd,one_smul]

lemma alpha_split (hd : 2 ≤ d) :
    pt (alpha d) = u d • (1 - proj d) + (-(d-1:ℝ) * u d) • proj d := by
  have h : (0:ℝ) < d := (dims hd).1
  have hs : (d:ℝ) • proj d = pt (sw (Fin d)) := by
    rw [proj,smul_smul,mul_inv_cancel₀ h.ne',one_smul]
  rw [alpha,anti,pt_smul,pt_smul,pt_sub,pt_one,←hs,smul_smul,
      show (rD d)⁻¹ * (1/2) = u d by rw [rD,u,inv_div,div_eq_mul_inv]; ring]
  module

lemma effect_split (hd : 2 ≤ d) (p : ℝ) :
    pt (effect d p) = z d p • (1 - proj d) + (-r d p * z d p) • proj d := by
  have h : (0:ℝ) < d := (dims hd).1
  have hs : (d:ℝ) • proj d = pt (sw (Fin d)) := by
    rw [proj,smul_smul,mul_inv_cancel₀ h.ne',one_smul]
  rw [effect,pt_smul,pt_sub,pt_one,pt_smul,←hs,smul_smul (tau d p),
      show tau d p * d = (1+r d p) by rw [tau,div_mul_cancel₀ _ h.ne']]
  module

def M (d : ℕ) (p : ℝ) := ((d:ℝ)^2 - 1) + ((d:ℝ)-1)^p

lemma m_pos (hd : 2 ≤ d) (p : ℝ) : 0 < M d p := by
  have h := (dims hd).2
  exact add_pos (by nlinarith) (Real.rpow_pos_of_pos (by linarith) _)

lemma alpha_moment (hd : 2 ≤ d) (p : ℝ) :
    HasMoment (pt (alpha d)) p (u d ^ p * M d p) := by
  rw [alpha_split hd]
  have h := (dims hd).2
  convert hasMoment_two (proj_pos d) (proj_sq hd) (u d) (-(d-1:ℝ) * u d) p using 1
  rw [abs_mul,abs_neg,abs_of_nonneg (u_pos hd).le,
      abs_of_nonneg (show 0 ≤ (d:ℝ) - 1 by linarith),tr_sub,tr_one,
      proj_trace hd,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      Real.mul_rpow (show 0 ≤ (d:ℝ) - 1 by linarith) (u_pos hd).le, M]
  ring

lemma effect_moment (hd : 2 ≤ d) (hpq : p.HolderConjugate q) :
    HasMoment (pt (effect d p)) q (z d p ^ q * M d p) := by
  rw [effect_split hd]
  have h := (dims hd).2
  convert hasMoment_two (proj_pos d) (proj_sq hd) (z d p) (-r d p * z d p) q using 1
  rw [abs_mul,abs_neg,abs_of_nonneg (z_pos hd p).le,
      abs_of_nonneg (r_pos hd p).le,tr_sub,tr_one,
      proj_trace hd,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      Real.mul_rpow (r_pos hd p).le (z_pos hd p).le, r,
      ← Real.rpow_mul (show 0 ≤ (d:ℝ)-1 by linarith), hpq.sub_one_mul_conj, M]
  ring

lemma scalar_identity (hd : 2 ≤ d) (p : ℝ) :
    u d * z d p * M d p = 1 := by
  have h := (dims hd).2
  have hpos := (dims hd).1
  have h1 : (0:ℝ) < (d:ℝ)-1 := by linarith
  have he : M d p = ((d:ℝ)*(d-1)) * (1 + tau d p) := by
    rw [M,tau,r,show ((d:ℝ) - 1)^p = ((d:ℝ) - 1) ^ (p-1) * ((d:ℝ) - 1) by
      rw [←Real.rpow_add_one h1.ne',sub_add_cancel]]
    field_simp
    ring
  rw [he,mul_mul_mul_comm, norm_z hd, u, inv_mul_cancel₀ (mul_pos hpos h1).ne',mul_one]

theorem norming_effect (hd : 2 ≤ d) (hpq : p.HolderConjugate q) (hp : p ≤ 2) :
    (effect d p).PosSemidef ∧ effect d p ≤ 1 ∧ effect d p * omega d = omega d ∧
    HasMoment (pt (omega d * (omega d)ᴴ)) p (u d ^ p * M d p) ∧
    HasMoment (pt (effect d p)) q (z d p ^ q * M d p) ∧
    (u d ^ p * M d p) ^ p⁻¹ * (z d p ^ q * M d p) ^ q⁻¹ = 1 := by
  rw [omega_purifies hd]
  refine ⟨effect_pos hd hp, effect_le hd p, effect_fixes hd p, alpha_moment hd p,
    effect_moment hd hpq, ?_⟩
  have hu := (u_pos hd).le
  have hz := (z_pos hd p).le
  have hm := m_pos hd p
  rw [Real.mul_rpow (Real.rpow_nonneg hu _) hm.le,
    Real.mul_rpow (Real.rpow_nonneg hz _) hm.le,
    ←Real.rpow_mul hu, ←Real.rpow_mul hz, mul_inv_cancel₀ hpq.ne_zero,
    mul_inv_cancel₀ hpq.symm.ne_zero, Real.rpow_one,Real.rpow_one,
    mul_mul_mul_comm,←Real.rpow_add hm,hpq.inv_add_inv_eq_one,
    Real.rpow_one, scalar_identity hd]

/-- At p = 1 the dual index is infinity, represented exactly by the
squared operator identity instead of a finite moment. -/
theorem norming_endpoint (hd : 2 ≤ d) :
    (effect d 1).PosSemidef ∧ effect d 1 ≤ 1 ∧ effect d 1 * omega d = omega d ∧
    HasMoment (pt (omega d * (omega d)ᴴ)) 1 (u d * M d 1) ∧
    (pt (effect d 1))ᴴ * pt (effect d 1) = (z d 1)^2 • (1 : Op (Dim d)) ∧
    u d * M d 1 * z d 1 = 1 := by
  rw [omega_purifies hd]
  refine ⟨effect_pos hd (by norm_num), effect_le hd 1, effect_fixes hd 1, ?_, ?_, ?_⟩
  · simpa only [Real.rpow_one] using alpha_moment hd 1
  · have split : pt (effect d 1) = z d 1 • (1 - (2:ℝ) • proj d) := by
      rw [effect_split hd, r, sub_self, Real.rpow_zero]
      module
    have hs : (1 - (2:ℝ) • proj d) * (1 - (2:ℝ) • proj d) = 1 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.mul_smul, proj_sq hd]
      module
    rw [split,conjTranspose_smul,star_trivial,conjTranspose_sub,conjTranspose_smul,
      conjTranspose_one, star_trivial,(proj_pos d).isHermitian.eq,Matrix.smul_mul,
      Matrix.mul_smul,hs,smul_smul,pow_two]
  · rw [mul_right_comm, scalar_identity hd]

end Signed
end

/-! # Transfer of two exact Schatten moments through a finite Kraus family

The two local Gram bounds can differ. All weights are explicit and no
unproved operator interpolation inequality is assumed.
-/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {p q : ℝ}
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]

lemma holder_weighted (hp : p.HolderConjugate q) (w x y : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (x i * y i)) ≤
      (∑ i, w i * |x i| ^ p) ^ p⁻¹ * (∑ i, w i * |y i| ^ q) ^ q⁻¹ := by
  let f (i : I) := w i ^ p⁻¹ * |x i|
  let g (i : I) := w i ^ q⁻¹ * |y i|
  have hf (i : I) : 0 ≤ f i :=
    mul_nonneg (Real.rpow_nonneg (hw i) _) (abs_nonneg _)
  have hg (i : I) : 0 ≤ g i :=
    mul_nonneg (Real.rpow_nonneg (hw i) _) (abs_nonneg _)
  have hs (i : I) : w i * (x i * y i) ≤ f i * g i := by
    rw [show f i * g i = (w i ^ p⁻¹ * |x i|) * (w i ^ q⁻¹ * |y i|) by rfl,
      mul_mul_mul_comm, ←Real.rpow_add_of_nonneg (hw i) hp.inv_nonneg hp.symm.inv_nonneg,
      hp.inv_add_inv_eq_one,Real.rpow_one, ←abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (hw i)
  have hf' (i : I) : f i ^ p = w i * |x i| ^ p := by
    dsimp [f]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (abs_nonneg _),
        ←Real.rpow_mul (hw i),inv_mul_cancel₀ hp.ne_zero,Real.rpow_one]
  have hg' (i : I) : g i ^ q = w i * |y i| ^ q := by
    dsimp [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (abs_nonneg _),
        ←Real.rpow_mul (hw i),inv_mul_cancel₀ hp.symm.ne_zero,Real.rpow_one]
  refine le_trans (Finset.sum_le_sum fun i _ => hs i) ?_
  have hv := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hp (fun i _ => hf i)
    (fun i _ => hg i)
  simpa only [one_div,hf',hg'] using hv

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def mass (w : J → ℝ) (K : J → Mat V U) (R : Op U) (S : Op V) : ℝ :=
  ∑ j, w j * tr (S * (K j * R * (K j)ᴴ))

lemma mass_nonneg {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (K : J → Mat V U)
    {R : Op U} {S : Op V} (hr : R.PosSemidef) (hs : S.PosSemidef) :
    0 ≤ mass w K R S :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j)
    (tr_mul_pos hs (hr.mul_mul_conjTranspose_same (K j)))

lemma mass_left (w : J → ℝ) (K : J → Mat V U) (P : I → Op U) (S : Op V) :
    (∑ i, mass w K (P i) S) = mass w K (∑ i, P i) S := by
  unfold mass
  rw [Finset.sum_comm]
  simp_rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sum,tr_sum,Finset.mul_sum]

lemma mass_right (w : J → ℝ) (K : J → Mat V U) (R : Op U) (Q : H → Op V) :
    (∑ k, mass w K R (Q k)) = mass w K R (∑ k, Q k) := by
  unfold mass
  rw [Finset.sum_comm]
  simp_rw [Matrix.sum_mul,tr_sum,Finset.mul_sum]

lemma mass_mul (w : J → ℝ) (K : J → Mat V U) (R : Op U) (S : Op V) (a b : ℝ) :
    mass w K (a • R) (b • S) = mass w K R S * (a * b) := by
  unfold mass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_smul,Matrix.smul_mul,tr_smul]
  ring

lemma col {w : J → ℝ} {K : J → Mat V U} {c : ℝ}
    (hc : (∑ j, w j • ((K j)ᴴ * K j)) ≤ c • (1 : Op U))
    {P : Op U} (hp : P.PosSemidef) :
    mass w K P 1 ≤ c * tr P := by
  have h := tr_mul_mono hc hp
  rw [Matrix.mul_sum,tr_sum,Matrix.mul_smul,Matrix.mul_one,tr_smul] at h
  refine le_trans (le_of_eq ?_) h
  unfold mass
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.one_mul,Matrix.mul_smul,tr_smul,tr_comm P, tr_input]

lemma row {w : J → ℝ} {K : J → Mat V U} {c : ℝ}
    (hc : (∑ j, w j • (K j * (K j)ᴴ)) ≤ c • (1 : Op V))
    {Q : Op V} (hq : Q.PosSemidef) :
    mass w K 1 Q ≤ c * tr Q := by
  have h := tr_mul_mono hc hq
  rw [Matrix.mul_sum,tr_sum,Matrix.mul_smul,Matrix.mul_one,tr_smul] at h
  simpa only [mass,Matrix.mul_one,Matrix.mul_smul,tr_smul] using h

theorem weighted_transfer (hpq : p.HolderConjugate q)
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (K : J → Mat V U)
    {a b : ℝ} (ha : (∑ j, w j • ((K j)ᴴ * K j)) ≤ a • (1 : Op U))
    (hb : (∑ j, w j • (K j * (K j)ᴴ)) ≤ b • (1 : Op V))
    {R : Op U} {S : Op V} {r s : ℝ} (hr : HasMoment R p r) (hs : HasMoment S q s) :
    mass w K R S ≤ (a*r) ^ p⁻¹ * (b*s) ^ q⁻¹ := by
  obtain ⟨I, fI, P, x, hP, _, _, hP1, rfl, rfl⟩ := hr
  obtain ⟨H, fH, Q, y, hQ, _, _, hQ1, rfl, rfl⟩ := hs
  let W : I × H → ℝ := fun t => mass w K (P t.1) (Q t.2)
  have hW (t : I × H) : 0 ≤ W t := mass_nonneg hw K (hP t.1) (hQ t.2)
  have e : mass w K (∑ i, x i • P i) (∑ k, y k • Q k) =
      ∑ t : I × H, W t * (x t.1 * y t.2) := by
    rw [Fintype.sum_prod_type,←mass_left]
    simp_rw [←mass_right, mass_mul]
    rfl
  have hx : (∑ t : I × H, W t * |x t.1| ^ p) ≤ a * ∑ i, |x i| ^ p * tr (P i) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [W, ← Finset.sum_mul, mass_right, hQ1]
    refine le_trans (mul_le_mul_of_nonneg_right (col ha (hP i))
      (Real.rpow_nonneg (abs_nonneg (x i)) p)) ?_
    exact le_of_eq (by ring)
  have hy : (∑ t : I × H, W t * |y t.2| ^ q) ≤ b * ∑ k, |y k| ^ q * tr (Q k) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [W, ← Finset.sum_mul, mass_left, hP1]
    refine le_trans (mul_le_mul_of_nonneg_right (row hb (hQ k))
      (Real.rpow_nonneg (abs_nonneg (y k)) q)) ?_
    exact le_of_eq (by ring)
  have h0x : 0 ≤ ∑ t : I × H, W t * |x t.1| ^ p :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hW t) (Real.rpow_nonneg (abs_nonneg _) _)
  have h0y : 0 ≤ ∑ t : I × H, W t * |y t.2| ^ q :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hW t) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [e]
  refine (holder_weighted hpq W (fun t => x t.1) (fun t => y t.2) hW).trans ?_
  exact mul_le_mul (Real.rpow_le_rpow h0x hx hpq.inv_nonneg)
    (Real.rpow_le_rpow h0y hy hpq.symm.inv_nonneg) (Real.rpow_nonneg h0y _)
    (Real.rpow_nonneg (h0x.trans hx) _)

end Signed
end

/-! # Local truncation and the two Gram constraints -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {U V A B F G C E J : Type}
  [Fintype U] [Fintype V] [Fintype A] [Fintype B] [Fintype F] [Fintype G]
  [Fintype C] [Fintype E] [Fintype J]
  [DecidableEq U] [DecidableEq V] [DecidableEq A] [DecidableEq B]
  [DecidableEq F] [DecidableEq G] [DecidableEq C] [DecidableEq E]

structure Clip (D : Mat V U) (b : ℝ) where
  P : Op V
  herm : P.IsHermitian
  proj : P * P = P
  loss : b * tr (1 - P) ≤ 1
  peak : (P * D) * (P * D)ᴴ ≤ (b * hs D) • (1 : Op V)

lemma clip_exists (D : Mat V U) {b : ℝ} (hb : 0 ≤ b) : Nonempty (Clip D b) := by
  obtain ⟨W,r,hw,hw',hr,hd,htr⟩ := spec (posSemidef_self_mul_conjTranspose D)
  let f (i : V) : ℝ := if r i ≤ b * hs D then 1 else 0
  have hD := hs_nonneg D
  change hs D = _ at htr
  refine ⟨⟨inBasis W f, inBasis_h W f, ?_, ?_, ?_⟩⟩
  · rw [inBasis_mul hw]
    congr 1
    funext i
    dsimp [f]
    split <;> simp
  · rw [inBasis_sub hw',inBasis_trace hw]
    rcases hD.eq_or_lt with hz | hz
    · have hc (i : V) : f i = 1 := by
        have h := Finset.single_le_sum (f := r) (fun j _ => hr j) (Finset.mem_univ i)
        rw [←htr, ←hz] at h
        simp [f,←hz,h]
      simp [hc]
    apply (mul_le_mul_iff_left₀ hz).mp
    rw [one_mul,mul_right_comm b,Finset.mul_sum]
    calc
      _ ≤ ∑ i, r i := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp [f]
        split
        · simpa using hr i
        · rename_i hgt
          simpa using (le_of_not_ge hgt)
      _ = _ := htr.symm
  · rw [conjTranspose_mul,(inBasis_h W f).eq,← Matrix.mul_assoc,Matrix.mul_assoc _ D Dᴴ,
        show D * Dᴴ = inBasis W r from hd, inBasis_mul hw, inBasis_mul hw]
    apply inBasis_le hw'
    intro i
    dsimp [f]
    split
    · simpa using ‹r i ≤ b * hs D›
    · simpa using mul_nonneg hb hD

variable {b : ℝ} {D : Mat V U}

omit [DecidableEq U] in
lemma Clip.pos (P : Clip D b) : P.P.PosSemidef := hproj_pos P.herm P.proj
omit [DecidableEq U] in
lemma Clip.le (P : Clip D b) : P.P ≤ 1 := hproj_le P.herm P.proj

lemma Clip.gram (P : Clip D b) : (P.P * D)ᴴ * (P.P * D) ≤ Dᴴ * D := by
  have h := conj_le P.le Dᴴ
  rw [conjTranspose_conjTranspose,Matrix.mul_one] at h
  rw [conjTranspose_mul,P.herm.eq,← Matrix.mul_assoc,Matrix.mul_assoc Dᴴ P.P,P.proj]
  exact h

lemma kron_order {P Q : Op U} {R S : Op V} (hp : P.PosSemidef)
    (hs : S.PosSemidef) (hpq : P ≤ Q) (hrs : R ≤ S) :
    P ⊗ₖ R ≤ Q ⊗ₖ S := by
  have h1 := (Matrix.le_iff.mp hpq).kronecker hs
  have h2 := hp.kronecker (Matrix.le_iff.mp hrs)
  rw [kron_sub_left] at h1
  rw [kron_sub_right] at h2
  exact (Matrix.le_iff.mpr h2).trans (Matrix.le_iff.mpr h1)

omit [Fintype U] [DecidableEq U] [DecidableEq V] in
lemma bar_gram (W : Mat V U) : (W.map star)ᴴ * W.map star = (Wᴴ * W)ᵀ := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

omit [Fintype V] [DecidableEq U] [DecidableEq V] in
lemma bar_out (W : Mat V U) : W.map star * (W.map star)ᴴ = (W * Wᴴ)ᵀ := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

omit [Fintype U] [DecidableEq U] in
lemma transp_order {P Q : Op U} (h : P ≤ Q) : Pᵀ ≤ Qᵀ := by
  apply Matrix.le_iff.mpr
  rw [← transpose_sub]
  exact (Matrix.le_iff.mp h).transpose

def bar (R : Mat F A) (W : Mat G B) := R ⊗ₖ W.map star

lemma bar_le {R : Mat F A} {W : Mat G B} {t s : ℝ}
    (P : Clip R t) (Q : Clip W s) :
    (bar (P.P * R) (Q.P * W))ᴴ * bar (P.P * R) (Q.P * W) ≤
      (bar R W)ᴴ * bar R W := by
  unfold bar
  rw [conjTranspose_kronecker,←mul_kronecker_mul,conjTranspose_kronecker,
     ←mul_kronecker_mul,bar_gram,bar_gram]
  exact kron_order (posSemidef_conjTranspose_mul_self _)
    (posSemidef_conjTranspose_mul_self _).transpose P.gram (transp_order Q.gram)

omit [DecidableEq A] in
lemma bar_peak {R : Mat F A} {W : Mat G B} {t s : ℝ} (hs₀ : 0 ≤ s)
    (P : Clip R t) (Q : Clip W s) :
    bar (P.P * R) (Q.P * W) * (bar (P.P * R) (Q.P * W))ᴴ ≤
      ((t * s) * hs (R ⊗ₖ W)) • (1 : Op (F × G)) := by
  unfold bar
  rw [conjTranspose_kronecker, ←mul_kronecker_mul, bar_out]
  have h := kron_order (posSemidef_self_mul_conjTranspose (P.P * R))
    ((Matrix.PosSemidef.one.smul (mul_nonneg hs₀ (hs_nonneg W))).transpose)
    P.peak (transp_order Q.peak)
  have hx : hs (R ⊗ₖ W) = hs R * hs W := by
    rw [MREGS.hs,conjTranspose_kronecker,←mul_kronecker_mul,
      tr_kron (posSemidef_self_mul_conjTranspose _).isHermitian
        (posSemidef_self_mul_conjTranspose _).isHermitian]
    rfl
  rw [transpose_smul, transpose_one, smul_kronecker, kronecker_smul, one_kronecker_one,
      smul_smul] at h
  rw [hx, mul_mul_mul_comm]
  exact h

end Signed
end

/-! # The two weighted Gram bounds of a clipped trace-preserving product channel -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {U V A B F G C E J : Type}
  [Fintype U] [Fintype V] [Fintype A] [Fintype B] [Fintype F] [Fintype G]
  [Fintype C] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq U] [DecidableEq A] [DecidableEq B]
  [DecidableEq F] [DecidableEq G] [DecidableEq C]

lemma scale_by {x : ℝ} (hx : 0 ≤ x) {S T : Op U} (h : S ≤ T) : x • S ≤ x • T := by
  rw [Matrix.le_iff,← smul_sub]
  exact (Matrix.le_iff.mp h).smul hx

lemma compressed_gram {D : J → Mat V U} {L : J → Mat C E}
    (h : Complete D L) (P : Op C) :
    ∑ j, hs (P * L j) • ((D j)ᴴ * D j) = hs P • (1 : Op U) := by
  have main := h.compress P
  have hh (X : Mat C E) : trace (Pᴴ * P * (X * Xᴴ)) = (hs (P * X) : ℂ) := by
    rw [← tr_hs,conjTranspose_mul,←Matrix.mul_assoc,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  simp_rw [hh,tr_hs P] at main
  ext u v
  have h' := congrArg (fun Z : Op U => Z u v) main
  simpa only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul] using h'

lemma flip_gram (R : Mat F A) (W : Mat G B) :
    pt ((R ⊗ₖ W)ᴴ * (R ⊗ₖ W)) = (bar R W)ᴴ * bar R W := by
  simpa only [bar,pt_one,Matrix.mul_one] using pt_pullback (1 : Op (F × G)) R W

lemma flip_sum (M : J → Op (A × B)) :
    pt (∑ j, M j) = ∑ j, pt (M j) := by
  ext i j
  simp only [pt,of_apply,Matrix.sum_apply]

variable {R : J → Mat F A} {W : J → Mat G B} {L : J → Mat C E}
    {t s : ℝ}

def clippedBar (P : ∀ j, Clip (R j) t) (Q : ∀ j, Clip (W j) s) (j : J) :=
  bar ((P j).P * R j) ((Q j).P * W j)

lemma clipped_columns (h : Complete (fun j => R j ⊗ₖ W j) L)
    (H : Op C) (P : ∀ j, Clip (R j) t) (Q : ∀ j, Clip (W j) s) :
    (∑ j, hs (H * L j) • ((clippedBar P Q j)ᴴ * clippedBar P Q j)) ≤
    hs H • (1 : Op (A × B)) := by
  have hfull := congrArg pt (compressed_gram h H)
  rw [flip_sum,pt_smul,pt_one] at hfull
  simp_rw [pt_smul,flip_gram] at hfull
  rw [← hfull]
  exact Finset.sum_le_sum fun j _ => scale_by (hs_nonneg _) (bar_le (P j) (Q j))

lemma clipped_rows (h : Complete (fun j => R j ⊗ₖ W j) L)
    (H : Op C) (P : ∀ j, Clip (R j) t) (Q : ∀ j, Clip (W j) s) (hs₀ : 0 ≤ s) :
    (∑ j, hs (H * L j) • (clippedBar P Q j * (clippedBar P Q j)ᴴ)) ≤
    (t * s * (hs H * Fintype.card (A × B))) • (1 : Op (F × G)) := by
  have hmass := h.mass H 1
  simp only [Matrix.mul_one,hs_gram,tr_one] at hmass
  refine le_trans (Finset.sum_le_sum fun j _ =>
    scale_by (hs_nonneg (H * L j)) (bar_peak hs₀ (P j) (Q j))) (le_of_eq ?_)
  simp_rw [smul_smul,mul_left_comm (hs (H * L _)) (t * s)]
  rw [← Finset.sum_smul, ←Finset.mul_sum,hmass]

lemma clipped_moments (h : Complete (fun j => R j ⊗ₖ W j) L)
    (H : Op C) (P : ∀ j, Clip (R j) t) (Q : ∀ j, Clip (W j) s) (hs₀ : 0 ≤ s)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {X : Op (A × B)} {T : Op (F × G)}
    {r v : ℝ} (hx : HasMoment (pt X) p r) (ht : HasMoment (pt T) q v) :
    (∑ j, hs (H * L j) * tr ((((P j).P * R j) ⊗ₖ ((Q j).P * W j))ᴴ * T *
      (((P j).P * R j) ⊗ₖ ((Q j).P * W j)) * X)) ≤
    (hs H * r) ^ p⁻¹ * (t * s * (hs H * Fintype.card (A × B)) * v) ^ q⁻¹ := by
  refine le_trans (le_of_eq ?_) (weighted_transfer hpq (fun j => hs_nonneg (H * L j))
    (clippedBar P Q) (clipped_columns h H P Q) (clipped_rows h H P Q hs₀) hx ht)
  unfold mass
  apply Finset.sum_congr rfl
  intro j _
  rw [← pt_trace, pt_pullback, tr_cov]
  rfl

end Signed
end

/-! # Clipping jointly on two flat target marginals -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {A B F G C E J : Type}
  [Fintype A] [Fintype B] [Fintype F] [Fintype G]
  [Fintype C] [Fintype E] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq F] [DecidableEq G] [DecidableEq C] [DecidableEq E]

structure Flat (Y : Mat (F × G) E) (u v : ℝ) : Prop where
  left : ∀ P : Op F, P.PosSemidef → tr ((Y * Yᴴ) * (P ⊗ₖ (1 : Op G))) ≤ u * tr P
  right : ∀ Q : Op G, Q.PosSemidef → tr ((Y * Yᴴ) * ((1 : Op F) ⊗ₖ Q)) ≤ v * tr Q

variable {Y : Mat (F × G) E} {u v : ℝ}
  {R : Mat F A} {W : Mat G B} {t s : ℝ}

lemma clip_product_le (P : Clip R t) (Q : Clip W s) :
    P.P ⊗ₖ Q.P ≤ (1 : Op (F × G)) := by
  simpa only [one_kronecker_one] using
    kron_order P.pos Matrix.PosSemidef.one P.le Q.le

lemma clip_complement_le (P : Clip R t) (Q : Clip W s) :
    (1 : Op (F × G)) - P.P ⊗ₖ Q.P ≤
      (1-P.P) ⊗ₖ (1 : Op G) + (1 : Op F) ⊗ₖ (1-Q.P) := by
  have h := ((Matrix.le_iff.mp P.le).kronecker (Matrix.le_iff.mp Q.le))
  rw [kron_sub_left,kron_sub_right,kron_sub_right,one_kronecker_one] at h
  apply Matrix.le_iff.mpr
  rw [kron_sub_left,kron_sub_right,one_kronecker_one]
  convert h using 1
  abel

lemma clip_loss (P : Clip R t) (Q : Clip W s) (h : Flat Y u v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t) (hs₀ : 0 < s) :
    hs (Y - (P.P ⊗ₖ Q.P) * Y) ≤ u/t + v/s := by
  refine (hs_test_loss _ (P.pos.kronecker Q.pos) (clip_product_le P Q) Y).trans ?_
  have htr := tr_mul_mono (clip_complement_le P Q) (posSemidef_self_mul_conjTranspose Y)
  rw [Matrix.mul_sub, Matrix.mul_one, tr_sub, Matrix.mul_add, tr_add, tr_comm (Y * Yᴴ)] at htr
  refine htr.trans (add_le_add
    ((h.left _ (Matrix.le_iff.mp P.le)).trans ?_)
    ((h.right _ (Matrix.le_iff.mp Q.le)).trans ?_))
  · rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mpr (by rw [mul_comm]; exact P.loss)) hu
  · rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hs₀).mpr (by rw [mul_comm]; exact Q.loss)) hv

lemma split_trace (Y W Z : Mat (F × G) E) :
    ‖trace (Yᴴ * Z)‖ ^ 2 ≤ 2 * hs Z * hs (Y-W) + 2 * ‖trace (Wᴴ * Z)‖ ^ 2 := by
  have h := hs_inner_cauchy Z (Y-W)
  have t : trace (Yᴴ * Z) = trace ((Y-W)ᴴ * Z) + trace (Wᴴ * Z) := by
    rw [conjTranspose_sub,Matrix.sub_mul,trace_sub,sub_add_cancel]
  rw [t]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖trace ((Y-W)ᴴ * Z)‖ - ‖trace (Wᴴ * Z)‖)]

end Signed
end

/-! # One-shot signed Schatten-price fidelity bound -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

variable {A B F G C E J : Type}
  [Fintype A] [Fintype B] [Fintype F] [Fintype G]
  [Fintype C] [Fintype E] [Fintype J]
  [DecidableEq A] [DecidableEq B] [DecidableEq F] [DecidableEq G] [DecidableEq C] [DecidableEq E]

variable {Y : Mat (F × G) E} {X : Mat (A × B) C} {u v : ℝ}
  {R : Mat F A} {W : Mat G B} {L : Mat C E} {t s b : ℝ}
  {H : Op C} {T : Op (F × G)}

lemma clip_branch (P : Clip R t) (Q : Clip W s) (h : Flat Y u v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t) (hs₀ : 0 < s)
    (hX : X * H = X) (hY : Yᴴ * Y ≤ b • (1 : Op E))
    (hT : T.PosSemidef) (hbT : T ≤ 1) (htY : T * Y = Y)
    (L : Mat C E) :
    ‖trace (Yᴴ * ((R ⊗ₖ W) * X * L))‖ ^ 2 ≤
      2 * hs ((R ⊗ₖ W) * X * L) * (u/t + v/s) +
      2 * b * (hs (H * L) * tr (((P.P * R) ⊗ₖ (Q.P * W))ᴴ * T *
        ((P.P * R) ⊗ₖ (Q.P * W)) * (X * Xᴴ))) := by
  refine (split_trace Y ((P.P ⊗ₖ Q.P) * Y) _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (clip_loss P Q h hu hv ht hs₀)
      (mul_nonneg (by norm_num) (hs_nonneg _))) ?_)
  let D := (P.P * R) ⊗ₖ (Q.P * W)
  have e :
      ((P.P ⊗ₖ Q.P) * Y)ᴴ * ((R ⊗ₖ W) * X * L) =
      Yᴴ * T * (D * X) * (H * L) := by
    have ty : Yᴴ * T = Yᴴ := by
      simpa only [conjTranspose_mul, hT.isHermitian.eq] using congrArg Matrix.conjTranspose htY
    rw [ty,conjTranspose_mul,conjTranspose_kronecker,P.herm.eq,Q.herm.eq]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Yᴴ, ← mul_kronecker_mul,Matrix.mul_assoc _ X H,hX]
  rw [e]
  apply le_trans (mul_le_mul_of_nonneg_left
    (transfer_branch D (H * L) X Y T hT hbT hY (S:=X * Xᴴ) le_rfl)
    (by norm_num : (0:ℝ) ≤ 2))
  dsimp [D]
  exact le_of_eq (by ring)

theorem finite_bound {R : J → Mat F A} {W : J → Mat G B} {L : J → Mat C E}
    (hc : Complete (fun j => R j ⊗ₖ W j) L)
    (h : Flat Y u v) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t) (hs₀ : 0 < s)
    (hX : X * H = X) (hnX : hs X = 1) (hb : 0 ≤ b) (hY : Yᴴ * Y ≤ b • (1 : Op E))
    (hT : T.PosSemidef) (hbT : T ≤ 1) (htY : T * Y = Y)
    {p q r z : ℝ} (hpq : p.HolderConjugate q)
    (hx : HasMoment (pt (X * Xᴴ)) p r) (hz : HasMoment (pt T) q z) :
    ‖amp (fun j => R j ⊗ₖ W j) L X Y‖ ^ 2 ≤
      2 * (u/t + v/s) + 2 * b *
        ((hs H * r) ^ p⁻¹ * (t * s * (hs H * Fintype.card (A × B)) * z) ^ q⁻¹) := by
  let P := fun j => Classical.choice (clip_exists (R j) ht.le)
  let Q := fun j => Classical.choice (clip_exists (W j) hs₀.le)
  rw [amp_sq]
  apply le_trans (Finset.sum_le_sum fun j _ =>
    clip_branch (P j) (Q j) h hu hv ht hs₀ hX hY hT hbT htY (L j))
  rw [Finset.sum_add_distrib,← Finset.sum_mul, ← Finset.mul_sum, hc.hs,hnX,
      mul_one, ←Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (clipped_moments hc H P Q hs₀.le hpq hx hz) (mul_nonneg (by norm_num) hb))

end Signed
end

/-! # Multiplicativity for heterogeneous families of certified spectra -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

section RightMarginal
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def rightMarg (W : Op (A × B)) : Op B :=
  Matrix.of fun i j => ∑ a, W (a,i) (a,j)

lemma rightMarg_trace (W : Op (A × B)) (U : Op B) :
    tr (((1 : Op A) ⊗ₖ U) * W) = tr (U * rightMarg W) := by
  simp only [tr,trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,one_apply,ite_mul,zero_mul,
    one_mul,rightMarg,of_apply,Finset.mul_sum]
  apply congrArg Complex.re
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp

lemma marginal_flat {X : Mat (A × B) C} {u v : ℝ}
    (ha : marginal (X * Xᴴ) = u • 1) (hb : rightMarg (X * Xᴴ) = v • 1) : Flat X u v := by
  constructor
  · intro P _
    rw [tr_comm,marginal_trace,ha, Matrix.mul_smul, Matrix.mul_one, tr_smul]
  · intro Q _
    rw [tr_comm,rightMarg_trace,hb, Matrix.mul_smul, Matrix.mul_one, tr_smul]
end RightMarginal

section Tensor
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

lemma bk_zero_of_eq_zero {X : ∀ i, Op (A i × B i)} (i : I) (h : X i = 0) :
    bk X = 0 := by
  ext a b
  simp only [bk,submatrix_apply,kron, of_apply,Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [h, Matrix.zero_apply]

lemma marginal_bk (X : ∀ i, Op (A i × B i)) :
    marginal (bk X) = kron (fun i => marginal (X i)) := by
  ext a b
  simp only [bk,submatrix_apply,kron, marginal, of_apply,Fintype.prod_sum,weave]
  rfl

lemma rightMarg_bk (X : ∀ i, Op (A i × B i)) :
    rightMarg (bk X) = kron (fun i => rightMarg (X i)) := by
  ext a b
  simp only [bk,submatrix_apply,kron, rightMarg, of_apply,Fintype.prod_sum,weave]
  rfl

lemma bk_tk (X : ∀ i, Mat (A i × B i) (C i)) (T : ∀ i, Op (A i × B i)) :
    bk T * tk X = tk (fun i => T i * X i) := by
  unfold bk tk
  rw [Matrix.submatrix_mul_equiv, kron_mul]

lemma tk_kron (X : ∀ i, Mat (A i × B i) (C i)) (H : ∀ i, Op (C i)) :
    tk X * kron H = tk (fun i => X i * H i) := by
  ext a b
  simp only [tk,kron,submatrix_apply,Matrix.mul_apply,of_apply,Fintype.prod_sum,Finset.prod_mul_distrib,id_eq]

lemma kron_hs (H : ∀ i, Op (C i)) : hs (kron H) = ∏ i, hs (H i) := by
  unfold hs tr
  rw [kron_adj,kron_mul,kron_trace]
  simp_rw [fun i => trace_pos_re (posSemidef_self_mul_conjTranspose (H i))]
  rw [← Complex.ofReal_prod,Complex.ofReal_re]
  rfl

lemma HasMoment.bk {p : ℝ} {R : ∀ i, Op (A i × B i)} {v : I → ℝ}
    (h : ∀ i, HasMoment (R i) p (v i)) :
    HasMoment (MREGS.bk R) p (∏ i, v i) := by
  unfold HasMoment at h
  choose J fi P x hp hp2 ho hu hb hv using h
  letI : ∀ i, Fintype (J i) := fi
  refine ⟨Ax J, inferInstance, fun r => MREGS.bk (fun i => P i (r i)),
    fun r => ∏ i, x i (r i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ => bk_pos (fun _ => hp _ _)
  · intro j
    simp only [bk_mul,hp2]
  · intro j k hjk
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hjk
    rw [bk_mul]
    exact bk_zero_of_eq_zero i (ho i _ _ hi)
  · rw [← bk_sum P]
    simp only [hu,bk_one]
  · simp_rw [←bk_smul]
    rw [←bk_sum (fun i j => x i j • P i j)]
    simp only [hb]
  · simp_rw [←hv, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.abs_prod,←Real.finsetProd_rpow _ (fun i => |x i (j i)|) (fun _ _ => abs_nonneg _) p,bk_tr
      (fun i => hp i (j i)), Finset.prod_mul_distrib]

end Tensor
end Signed
end


/-! # Multiplicative price witnesses on tested states -/
open Matrix MREGS
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Signed

def vol (A : Type) [Fintype A] := (Fintype.card A : ℝ)

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  {X : Mat (A × B) C} {p q : ℝ}

structure Certificate (X : Mat (A × B) C) (p q : ℝ) where
  H : Op C
  T : Op (A × B)
  src : ℝ
  dual : ℝ
  volA : 0 < vol A
  volB : 0 < vol B
  anc : 0 < hs H
  srcPos : 0 < src
  dualPos : 0 < dual
  normalized : hs X = 1
  keep : X * H = X
  cap : Xᴴ * X ≤ (hs H)⁻¹ • (1 : Op C)
  left : marginal (X * Xᴴ) = (vol A)⁻¹ • 1
  right : rightMarg (X * Xᴴ) = (vol B)⁻¹ • 1
  tpos : T.PosSemidef
  tle : T ≤ 1
  test : T * X = X
  sMom : HasMoment (pt (X * Xᴴ)) p src
  tMom : HasMoment (pt T) q dual
  matchNorm : src ^ p⁻¹ * dual ^ q⁻¹ = 1

namespace Certificate
def weight (S : Certificate X p q) : ℝ :=
  hs S.H * (vol A * vol B) ^ q⁻¹ * S.src ^ p⁻¹

lemma weight_pos (S : Certificate X p q) : 0 < S.weight :=
  mul_pos (mul_pos S.anc (Real.rpow_pos_of_pos (mul_pos S.volA S.volB) _))
    (Real.rpow_pos_of_pos S.srcPos _)

lemma flat (S : Certificate X p q) : Flat X (vol A)⁻¹ (vol B)⁻¹ :=
  marginal_flat S.left S.right

section Tensor
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (C i)]

lemma vol_ax (A : I → Type) [∀ i, Fintype (A i)] :
    vol (Ax A) = ∏ i, vol (A i) := by
  simp [vol,Ax,Fintype.card_pi]

variable {Z : ∀ i, Mat (A i × B i) (C i)}

def combine (S : ∀ i, Certificate (Z i) p q) : Certificate (tk Z) p q where
  H := kron (fun i => (S i).H)
  T := bk (fun i => (S i).T)
  src := ∏ i, (S i).src
  dual := ∏ i, (S i).dual
  volA := by rw [vol_ax]; exact Finset.prod_pos fun i _ => (S i).volA
  volB := by rw [vol_ax]; exact Finset.prod_pos fun i _ => (S i).volB
  anc := by rw [kron_hs]; exact Finset.prod_pos fun i _ => (S i).anc
  srcPos := Finset.prod_pos fun i _ => (S i).srcPos
  dualPos := Finset.prod_pos fun i _ => (S i).dualPos
  normalized := by simp only [tk_norm, fun i => (S i).normalized,Finset.prod_const_one]
  keep := by simp only [tk_kron, fun i => (S i).keep]
  cap := by
    rw [gram_right]
    have h := kron_le (fun i => posSemidef_conjTranspose_mul_self (Z i))
      (fun i => (S i).cap)
    rw [kron_smul,kron_one,Finset.prod_inv_distrib] at h
    rwa [kron_hs]
  left := by
    simp only [gram_left,marginal_bk, fun i => (S i).left,kron_smul,kron_one,
      Finset.prod_inv_distrib,vol_ax]
  right := by
    simp only [gram_left,rightMarg_bk, fun i => (S i).right,kron_smul,kron_one,
      Finset.prod_inv_distrib,vol_ax]
  tpos := bk_pos fun i => (S i).tpos
  tle := by
    simpa only [bk_one] using bk_le (fun i => (S i).tpos) (fun i => (S i).tle)
  test := by simp only [bk_tk, fun i => (S i).test]
  sMom := by
    rw [gram_left,pt_bk]
    exact HasMoment.bk (fun i => (S i).sMom)
  tMom := by
    rw [pt_bk]
    exact HasMoment.bk (fun i => (S i).tMom)
  matchNorm := by
    rw [← Real.finsetProd_rpow _ _ (fun i _ => (S i).srcPos.le),
        ← Real.finsetProd_rpow _ _ (fun i _ => (S i).dualPos.le),
        ←Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => (S i).matchNorm

lemma weight_combine (S : ∀ i, Certificate (Z i) p q) :
    (combine S).weight = ∏ i, (S i).weight := by
  simp only [weight,combine,kron_hs,vol_ax,← Finset.prod_mul_distrib]
  rw [←Real.finsetProd_rpow _ _ (fun i _ => (mul_pos (S i).volA (S i).volB).le),
    ←Real.finsetProd_rpow _ _ (fun i _ => (S i).srcPos.le)]
  simp only [Finset.prod_mul_distrib]

end Tensor
end Certificate
end Signed
end
