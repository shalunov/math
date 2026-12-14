module

public import DiscrepancyCore
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! # Square minors, the Hadamard bound, and a uniform threshold

This file gives a direct rational Gram elimination proof of the required
determinant estimate. It proves the denominator characterization without
exceptions as soon as there are six rows, or the edge size is at least
594. The low-order finite proof is independent of the matrix estimates.
-/

namespace BinaryDiscrepancy

open Matrix
variable {I J : Type} [Fintype I] [Fintype J]
variable {B : I → J → ℕ} {w : J → ℕ} {d : ℕ}

omit [Fintype I] in
lemma make_full [Nonempty I] (hb : Binary B) (hw : Ray B w d) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (A : I → K → ℕ) (v : K → ℕ),
    Binary A ∧ Ray A v d ∧ ∀ j, 0 < v j := by
  classical
  let K := ↥(used w)
  let f : K → J := Subtype.val
  let A := fun (i : I) (k : K) => B i (f k)
  let v : K → ℕ := fun k => w (f k)
  obtain ⟨j,hj⟩ := hw.2.1.nonempty hw.1
  let _ : Nonempty K := ⟨⟨j,hj⟩⟩
  have hin : ∀ (x : K → ℕ) k, relabel f x (f k) = x k := by
    intro x k
    unfold relabel
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hne
      exact ite_eq_right (fun h => hne (Subtype.ext h.symm))
    · simp
  have hv : relabel f v = w := by
    funext j
    by_cases h : 0 < w j
    · exact hin v ⟨j,h⟩
    rw [Nat.eq_zero_of_not_pos h]
    apply Nat.eq_zero_of_not_pos
    intro h'
    obtain ⟨k,_,hk⟩ := relabel_used h'
    apply h
    rw [← hk]
    exact k.property
  refine ⟨K, inferInstance, inferInstance, A, v, fun i k => hb i (f k),
    ⟨hw.1,?_,?_⟩, fun k => k.property⟩
  · intro i
    change row (fun i k => B i (f k)) v i = d
    rw [← row_relabel,hv,hw.2.1 i]
  intro x e _ he
  have hu : Uniform B (relabel f x) e := fun i => by
    rw [row_relabel]; exact he i
  have hs : used (relabel f x) ⊆ used w := by
    intro j hj
    obtain ⟨k,_,hk⟩ := relabel_used hj
    rw [← hk]
    exact k.property
  obtain ⟨k,hk,hx⟩ := hw.2.2 _ _ hs hu
  refine ⟨k,hk,?_⟩
  funext l
  rw [← hin x l,hx]
  rfl

omit [Fintype I] in
lemma Ray.zero_kernel (hw : Ray B w d) (hp : ∀ j, 0 < w j)
    {q : J → ℤ} (hq : ∀ i, irow B q i = 0) : ∀ j, q j = 0 := by
  obtain ⟨C,hC⟩ := max_shift (show Encodes w q from fun j hj => False.elim ((hp j).ne' hj))
  obtain ⟨x,hx,he⟩ := hC C le_rfl
  have hu : Uniform B x (C*d) := by
    intro i
    apply Nat.cast_injective (R:=ℤ)
    rw [← irow_lift,he,irow_add,hq i,irow_times,irow_lift,hw.2.1 i]
    simp
  obtain ⟨k,hk,hx'⟩ := hw.2.2 _ _ hx hu
  have hck := Nat.eq_of_mul_eq_mul_right hw.1 hk
  subst k x
  intro j
  have hj := congrFun he j
  simp [liftN,scaled,times] at hj
  exact hj

def intMat (B : I → J → ℕ) : Matrix I J ℤ := Matrix.of fun i j => B i j

def ratMat (B : I → J → ℕ) := (intMat B).map (Int.castRingHom ℚ)

omit [Fintype I] in
lemma Ray.full_columns (hw : Ray B w d) (hp : ∀ j, 0 < w j) :
    LinearIndependent ℚ (ratMat B).col := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro q he
  apply hw.zero_kernel hp
  intro i
  have hi := congrFun he i
  simp only [Finset.sum_apply, zsmul_eq_mul,
    Pi.zero_apply] at hi
  apply Int.cast_injective (α:=ℚ)
  rw [irow, Int.cast_sum, Int.cast_zero]
  refine (Finset.sum_congr rfl ?_).trans hi
  intro j _
  rw [Int.cast_mul,mul_comm]
  rfl

lemma pick_rows (hw : Ray B w d) (hp : ∀ j, 0 < w j) [DecidableEq J] :
    Fintype.card J ≤ Fintype.card I ∧
      ∃ g : J → I, (intMat fun j k => B (g j) k).det ≠ 0 := by
  classical
  let A := ratMat B
  obtain ⟨K,f,hf,he,hi⟩ := exists_linearIndependent' ℚ A.row
  let _ : Fintype K := Fintype.ofInjective f hf
  have hc : Fintype.card K = Fintype.card J := by
    rw [← finrank_span_eq_card hi, he, ← Matrix.rank_eq_finrank_span_row,
      Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card (hw.full_columns hp)]
  let e := Fintype.equivOfCardEq hc.symm
  let g := f ∘ e
  refine ⟨hc ▸ Fintype.card_le_of_injective f hf, g, ?_⟩
  let D := fun j k => B (g j) k
  have hli : LinearIndependent ℚ (ratMat D).row := hi.comp e e.injective
  have hdet := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli))
  intro hz
  apply hdet
  change ((Int.castRingHom ℚ).mapMatrix (intMat fun j k => B (g j) k)).det = 0
  rw [← RingHom.map_det,hz,map_zero]

section Square
variable [DecidableEq J] {D : J → J → ℕ}

lemma unique_uniform (hd : (intMat D).det ≠ 0) {x y : J → ℕ}
    (hx : Uniform D x d) (hy : Uniform D y d) : x = y := by
  have he : liftN x = liftN y := by
    apply (Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hd))
    funext j
    change irow D (liftN x) j = irow D (liftN y) j
    rw [irow_lift,irow_lift,hx j,hy j]
  exact funext fun j => Int.ofNat_inj.mp (congrFun he j)

omit [Fintype I] in
lemma Ray.square (hw : Ray B w d) (g : J → I)
    (hd : (intMat fun j k => B (g j) k).det ≠ 0) :
    Ray (fun j k => B (g j) k) w d := by
  let D := fun j k => B (g j) k
  have hu : Uniform D w d := fun j => hw.2.1 (g j)
  refine ⟨hw.1,hu,?_⟩
  intro x e hx he
  have hde : scaled d x = scaled e w :=
    unique_uniform hd (he.scale _) (by rw [Nat.mul_comm]; exact hu.scale _)
  apply hw.2.2 _ _ hx
  intro i
  apply Nat.eq_of_mul_eq_mul_left hw.1
  have hscale : row B (scaled d x) i = d * row B x i := by
    unfold row scaled
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Nat.mul_left_comm _ _ _)
  rw [← hscale,hde,hw.2.1.scale e i,Nat.mul_comm]

/-- The integral image of the square minor has index given by its determinant. -/
lemma index_minor {M : ℕ} (hd : (intMat D).det ≠ 0)
    (hm : (intMat D).det.natAbs ≤ M) : IndexBound D M := by
  classical
  let L := Matrix.toLin' (intMat D)
  let N := LinearMap.range L
  have hi : Function.Injective L :=
    Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero hd)
  let e := LinearEquiv.ofInjective L hi
  have hc : (LinearMap.det L).natAbs = Nat.card ((J → ℤ) ⧸ N) :=
    Submodule.natAbs_det_equiv N e
  rw [show L = Matrix.toLin' (intMat D) from rfl, LinearMap.det_toLin'] at hc
  have hp : Nat.card ((J → ℤ) ⧸ N) ≠ 0 := hc ▸ Int.natAbs_ne_zero.mpr hd
  let _ := Nat.finite_of_card_ne_zero hp
  let _ := Fintype.ofFinite ((J → ℤ) ⧸ N)
  refine ⟨(J → ℤ) ⧸ N, inferInstance, ?_, Submodule.Quotient.mk, ?_⟩
  · rw [← Nat.card_eq_fintype_card, ← hc]
    exact hm
  intro a b he
  obtain ⟨q,hq⟩ := (Submodule.Quotient.eq N).mp he
  exact ⟨q, fun i => congrFun hq.symm i⟩

lemma controls_minor {M : ℕ} (hb : Binary D) (hd : (intMat D).det ≠ 0)
    (hm : ∀ H : J → J → ℕ, Binary H → (intMat H).det.natAbs ≤ M) : Controls D M := by
  classical
  let A := intMat D
  have hs : ∃ t : ℤ, 0 < t * A.det ∧ (t = 1 ∨ t = -1) := by
    rcases lt_or_gt_of_ne hd with h|h
    · exact ⟨-1,by simpa [A] using h,Or.inr rfl⟩
    · exact ⟨1,by simpa [A] using h,Or.inl rfl⟩
  obtain ⟨t,ht,ht'⟩ := hs
  intro j
  refine ⟨fun i => t*A.adjugate j i, t*A.det,ht,?_,?_⟩
  · intro q
    simp only [mul_assoc, ← Finset.mul_sum]
    change t * ((A.adjugate *ᵥ (A *ᵥ q)) j) = _
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  intro b h
  let H := fun (i k : J) => if k=j then b i else D i k
  have hu : A.updateCol j (liftN b) = intMat H := by
    ext i k
    by_cases hk : k=j <;> simp [H,hk,A,liftN,intMat]
  have hh : Binary H := by
    intro i k
    unfold H
    split
    · exact h i
    · exact hb i k
  simp only [mul_assoc, ← Finset.mul_sum]
  change t * ((A.adjugate *ᵥ liftN b) j) ≤ _
  rw [← Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_apply,hu]
  have h' := hm H hh
  rcases ht' with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> omega

end Square

section Gram

def residual (x y : J → ℚ) := y - ((y ⬝ᵥ x) * (x ⬝ᵥ x)⁻¹) • x

lemma sq_dot_nn (x : J → ℚ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma residual_dot (x y z : J → ℚ) (hx : x ⬝ᵥ x ≠ 0) :
    residual x y ⬝ᵥ residual x z = y ⬝ᵥ z - (y ⬝ᵥ x) * (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ z) := by
  have hz : residual x y ⬝ᵥ x = 0 := by
    unfold residual
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hx,mul_one,sub_self]
  unfold residual at hz ⊢
  rw [dotProduct_sub,dotProduct_smul,hz,smul_zero,sub_zero,sub_dotProduct,
    smul_dotProduct,smul_eq_mul]

lemma residual_sq_le (x y : J → ℚ) (hx : x ⬝ᵥ x ≠ 0) :
    residual x y ⬝ᵥ residual x y ≤ y ⬝ᵥ y := by
  rw [residual_dot x y y hx,dotProduct_comm x y,mul_right_comm]
  exact sub_le_self _ (mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (sq_dot_nn x)))

def sqGram (X : I → J → ℚ) : Matrix I I ℚ := Matrix.of fun i j => X i ⬝ᵥ X j

lemma residual_det [DecidableEq I] (X : (Unit ⊕ I) → J → ℚ)
    (hx : X (.inl ()) ⬝ᵥ X (.inl ()) ≠ 0) :
    (sqGram X).det = (X (.inl ()) ⬝ᵥ X (.inl ())) *
      (sqGram (fun i : I => residual (X (.inl ())) (X (.inr i)))).det := by
  let x := X (.inl ())
  let a := x ⬝ᵥ x
  let Y := fun i : I => X (.inr i)
  let A : Matrix Unit Unit ℚ := Matrix.of fun _ _ => a
  let A' : Matrix Unit Unit ℚ := Matrix.of fun _ _ => a⁻¹
  let B : Matrix Unit I ℚ := Matrix.of fun _ i => x ⬝ᵥ Y i
  let C : Matrix I Unit ℚ := Matrix.of fun i _ => Y i ⬝ᵥ x
  have hA : A' * A = 1 := by
    ext i j
    cases i; cases j
    simp [A', A, Matrix.mul_apply,inv_mul_cancel₀ (show a ≠ 0 from hx)]
  have hA' : A * A' = 1 := by
    ext i j
    cases i; cases j
    simp [A', A, Matrix.mul_apply,mul_inv_cancel₀ (show a ≠ 0 from hx)]
  let _ : Invertible A := ⟨A',hA,hA'⟩
  have hG : sqGram X = Matrix.fromBlocks A B C (sqGram Y) := by
    ext i j
    cases i <;> cases j <;> rfl
  have hS : sqGram Y - C * ⅟A * B = sqGram (fun i : I => residual x (Y i)) := by
    ext i j
    rw [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique,Matrix.mul_apply,Fintype.sum_unique]
    exact (residual_dot x (Y i) (Y j) hx).symm
  rw [hG,Matrix.det_fromBlocks₁₁,hS,Matrix.det_unique]
  rfl

lemma gram_bound_aux (R : ℚ) (hr : 0 ≤ R) (n : ℕ) :
    ∀ {K : Type} [Fintype K] [DecidableEq K], Fintype.card K = n →
    ∀ X : K → J → ℚ, (∀ i, X i ⬝ᵥ X i ≤ R) → (sqGram X).det ≤ R^n := by
  induction n with
  | zero =>
    intro K _ _ hK X _
    let _ := Fintype.card_eq_zero_iff.mp hK
    rw [Matrix.det_isEmpty,pow_zero]
  | succ n ih =>
    intro K _ _ hK X hX
    obtain ⟨k⟩ := Fintype.card_pos_iff.mp (hK.symm ▸ Nat.succ_pos n : 0<Fintype.card K)
    let L := { l : K // l ≠ k }
    let e : Unit ⊕ L ≃ K := (Equiv.sumComm Unit L).trans
      ((Equiv.optionEquivSumPUnit L).symm.trans (Equiv.optionSubtypeNe k))
    have hL := Fintype.card_congr e
    rw [Fintype.card_sum,Fintype.card_unit,hK] at hL
    let Y := fun i => X (e i)
    have hY : (sqGram X).det = (sqGram Y).det :=
      (Matrix.det_submatrix_equiv_self e (sqGram X)).symm
    rw [hY]
    let x := Y (.inl ())
    by_cases hx : x ⬝ᵥ x = 0
    · have he : (sqGram Y).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero (.inl ())
        intro i
        change x ⬝ᵥ Y i = 0
        rw [dotProduct_self_eq_zero.mp hx,zero_dotProduct]
      rw [he]
      exact pow_nonneg hr _
    let Z := fun i : L => residual x (Y (.inr i))
    have hZ : ∀ i, Z i ⬝ᵥ Z i ≤ R := fun i =>
      (residual_sq_le x _ hx).trans (hX _)
    rw [residual_det Y hx,pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left (ih (by omega) Z hZ) (sq_dot_nn x))
      (mul_le_mul_of_nonneg_right (hX _) (pow_nonneg hr _))

lemma square_hadamard [DecidableEq I] (A : Matrix I I ℚ) (R : ℚ)
    (hr : 0 ≤ R) (h : ∀ i, A i ⬝ᵥ A i ≤ R) :
    A.det^2 ≤ R^Fintype.card I := by
  have hG : sqGram A = A * Aᵀ := rfl
  have hh := gram_bound_aux R hr _ rfl A h
  rw [hG,Matrix.det_mul,Matrix.det_transpose,← sq] at hh
  exact hh

end Gram

section Border
variable [DecidableEq J]

/-- Border by a row and a column of ones, with signs in the old block. -/
def border (D : J → J → ℕ) : Matrix (Unit ⊕ J) (Unit ⊕ J) ℚ :=
  Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1)
    (Matrix.of fun i j => 1 - 2 * ratMat D i j)

lemma border_det (D : J → J → ℕ) :
    (border D).det = (-2:ℚ)^Fintype.card J * ((intMat D).det:ℚ) := by
  rw [border,Matrix.det_fromBlocks_one₁₁]
  have hd : (ratMat D).det = ((intMat D).det:ℚ) :=
    ((Int.castRingHom ℚ).map_det (intMat D)).symm
  rw [← hd, ← Matrix.det_smul]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

omit [Fintype J] [DecidableEq J] in
lemma border_signs {D : J → J → ℕ} (hb : Binary D) (i j : Unit ⊕ J) :
    border D i j * border D i j = 1 := by
  cases i with
  | inl i =>
    cases i
    cases j with
    | inl j => cases j; simp [border]
    | inr j => simp [border]
  | inr i =>
    cases j with
    | inl j => simp [border]
    | inr j =>
      have h : D i j = 0 ∨ D i j = 1 := by have := hb i j; omega
      rcases h with h|h <;> norm_num [border,ratMat,intMat,h]

omit [DecidableEq J] in
lemma border_norm {D : J → J → ℕ} (hb : Binary D) (i : Unit ⊕ J) :
    border D i ⬝ᵥ border D i ≤ (Fintype.card J:ℚ)+1 := by
  simp [dotProduct,border_signs hb,Fintype.card_sum,add_comm]

lemma det_meets {D : J → J → ℕ} (hb : Binary D) :
    MeetsHadamard (Fintype.card J) (intMat D).det.natAbs := by
  have h := square_hadamard (border D) ((Fintype.card J:ℚ)+1)
    (by positivity) (border_norm hb)
  rw [border_det, Fintype.card_sum,Fintype.card_unit, Nat.add_comm 1,
    mul_pow, ← pow_mul, Nat.mul_comm _ 2, pow_mul,show (-2:ℚ)^2=4 from by norm_num,
    mul_comm, ← sq_abs] at h
  unfold MeetsHadamard
  have ha : ((intMat D).det.natAbs : ℚ) = |((intMat D).det:ℚ)| := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  rw [← ha] at h
  exact_mod_cast h

end Border

lemma MeetsHadamard.next {s M : ℕ} (h : MeetsHadamard s M) :
    MeetsHadamard (s+1) M := by
  unfold MeetsHadamard at *
  rw [pow_succ 4,← mul_assoc]
  refine (Nat.mul_le_mul_right 4 h).trans ?_
  rcases s with _|(_|s)
  · decide
  · decide
  rw [pow_succ (s+2+1+1)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

lemma MeetsHadamard.mono {s t M : ℕ} (h : MeetsHadamard s M) (le : s ≤ t) :
    MeetsHadamard t M := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.next

theorem minor_theorem : MinorTheorem := by
  classical
  intro s d hs h
  let _ : NeZero s := ⟨by omega⟩
  obtain ⟨w,hw⟩ := h.exists_ray
  obtain ⟨J,inst,hJ,B,v,hb,hv,hp⟩ := make_full (binary_incidence _) hw
  obtain ⟨hcard,g,hd⟩ := pick_rows hv hp
  rw [Fintype.card_fin] at hcard
  let D := fun i j => B (g i) j
  have hD : Binary D := fun i j => hb _ _
  have hm : ∀ H : J → J → ℕ, Binary H → (intMat H).det.natAbs ≤ hcap s := by
    intro H hH
    exact hcap_spec.mpr ((det_meets hH).mono hcard)
  exact ⟨J,inst,hJ,hcard,D,v,hD,hv.square g hd,hp,index_minor hd (hm D hD),
    controls_minor hD hd hm⟩

section DenominatorLaw
variable {s n N d : ℕ}

open Classical in
/-- The finite ladder obtained by taking the lcm of all realized denominators. -/
noncomputable def denomLCM (s : ℕ) : ℕ :=
  ((Finset.range (hcap s+1)).filter (fun d => 0<d ∧ t d≤s)).lcm id

lemma denomLCM_pos (s : ℕ) : 0 < denomLCM s := by
  classical
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro d hd
  exact (Finset.mem_filter.mp hd).2.1.ne'

lemma ladder_iff_denomLCM (hs : 0<s) : Ladder s n ↔ denomLCM s ∣ n := by
  classical
  unfold denomLCM
  rw [Finset.lcm_dvd_iff]
  constructor
  · intro h d hd
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hd
    exact h d ((t_iff h₁ hs).mp h₂)
  intro h d hd
  exact h d (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (minor_theorem s d hs hd).le),hd.1,(t_iff hd.1 hs).mpr hd⟩)

lemma denomLCM_mono {r : ℕ} (hr : 0<r) (hrs : r≤s) : denomLCM r ∣ denomLCM s := by
  have hs := Nat.lt_of_lt_of_le hr hrs
  apply (ladder_iff_denomLCM hr).mp
  intro d hd
  exact (ladder_iff_denomLCM hs).mpr dvd_rfl d
    ((t_iff hd.1 hs).mp (((t_iff hd.1 hr).mpr hd).trans hrs))

lemma f_lower_iff {s N : ℕ} (hs : 0<s) (hn : 0<N)
    (h : ∀ n, N = 2*n → Ladder s n → AllBalanced (Fin s) n) :
    s < f N ↔ 2 * denomLCM s ∣ N := by
  rw [f_iff hn hs]
  constructor
  · rintro ⟨he,hb⟩
    have hl := force_ladder minor_theorem (by omega : 0<N/2) hb
    simpa only [Nat.mul_div_cancel' he] using
      Nat.mul_dvd_mul_left 2 ((ladder_iff_denomLCM hs).mp hl)
  intro he
  have hd : 2 ∣ N := dvd_trans (dvd_mul_right _ _) he
  refine ⟨hd,h _ (Nat.mul_div_cancel' hd).symm ((ladder_iff_denomLCM hs).mpr ?_)⟩
  apply Nat.dvd_of_mul_dvd_mul_left (show 0<2 by omega)
  rw [Nat.mul_div_cancel' hd]
  exact he

/-- For six or more rows the criterion is exact at *every* positive size;
for fewer rows this proof applies once the uniformity is at least 594. -/
theorem discrepancy_lcm (hs : 0<s) (hn : 0<N) (h : 6≤s ∨ 594≤N) :
    s < f N ↔ 2 * denomLCM s ∣ N := by
  apply f_lower_iff hs hn
  intro n he hl
  have hp : 0<n := by omega
  by_cases hu : 6≤s
  · exact high_ladder minor_theorem hp hu hl
  let _ : NeZero s := ⟨hs.ne'⟩
  apply balance_from_bound (M:=hcap s) hp (fun d hd => ⟨(minor_theorem s d hs hd).le,hl d hd⟩)
  refine le_trans (b:=297) ?_ (by omega)
  rcases (show s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

theorem discrepancy_test (hs : 0<s) (hn : 0<N) (h : 6≤s ∨ 594≤N) :
    s < f N ↔ ∀ d, 0<d → t d≤s → 2*d∣N := by
  rw [discrepancy_lcm hs hn h]
  constructor
  · intro he d hp hd
    exact dvd_trans (Nat.mul_dvd_mul_left 2
      ((ladder_iff_denomLCM hs).mpr dvd_rfl d ((t_iff hp hs).mp hd))) he
  intro ht
  have hd : 2∣N := by
    have h₁ := (t_iff (d:=1) (by omega) hs).mpr (initial_frame.denominator hs)
    simpa using ht _ (by omega) h₁
  suffices hh : denomLCM s ∣ N/2 by
    simpa only [Nat.mul_div_cancel' hd] using Nat.mul_dvd_mul_left 2 hh
  apply (ladder_iff_denomLCM hs).mp
  intro d h'
  apply Nat.dvd_of_mul_dvd_mul_left (show 0<2 by omega)
  rw [Nat.mul_div_cancel' hd]
  exact ht d h'.1 ((t_iff h'.1 hs).mpr h')

/-- Positive inverse image of the all-ones vector, with exact denominator d.
The row/column index type is arbitrary and finite. -/
def InverseRealization [DecidableEq J] (D : J → J → ℕ) (d : ℕ) : Prop :=
  let p := (ratMat D)⁻¹ *ᵥ (fun _ => (1:ℚ))
  Binary D ∧ (intMat D).det ≠ 0 ∧ (∀ j, 0 < p j) ∧ Clears p d ∧
    ∀ n, Clears p n → d ∣ n

lemma rat_unit [DecidableEq J] {D : J → J → ℕ} (hd : (intMat D).det ≠ 0) :
    IsUnit (ratMat D).det := by
  have h : (ratMat D).det = ((intMat D).det:ℚ) :=
    ((Int.castRingHom ℚ).map_det (intMat D)).symm
  rw [h,isUnit_iff_ne_zero]
  exact_mod_cast hd

omit [Fintype I] in
lemma solution_mulVec {p : J → ℚ} :
    (ratMat B) *ᵥ p = (fun _ => (1:ℚ)) ↔ ∀ i, ∑ j, (B i j : ℚ) * p j = 1 := by
  rw [funext_iff]
  simp [Matrix.mulVec,dotProduct,ratMat,intMat]

lemma inverse_of_ray [DecidableEq J] {D : J → J → ℕ}
    (hb : Binary D) (hd : (intMat D).det ≠ 0)
    (hw : Ray D w d) (hp : ∀ j, 0 < w j) : InverseRealization D d := by
  have hsol := solution_of_uniform hw.2.1 hw.1 Set.Subset.rfl
  have he : (ratMat D)⁻¹ *ᵥ (fun _ => (1:ℚ)) = normed w d := by
    rw [← solution_mulVec.mpr hsol.2.2,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (rat_unit hd),Matrix.one_mulVec]
  unfold InverseRealization
  rw [he]
  refine ⟨hb,hd,fun j => div_pos (Nat.cast_pos.mpr (hp j)) (Nat.cast_pos.mpr hw.1),
    ⟨w,clear_normed w hw.1⟩,?_⟩
  rintro n ⟨x,hx⟩
  exact hw.dvd (uniform_of_clear hsol hx) (support_of_clear hsol hx)

lemma InverseRealization.realizes [DecidableEq J] {D : J → J → ℕ}
    (hd : 0 < d) (h : InverseRealization D d) : ExactDenominator D d := by
  let p := (ratMat D)⁻¹ *ᵥ (fun _ => (1:ℚ))
  obtain ⟨_,hD,hp,hc,hmin⟩ := h
  have hmul : (ratMat D) *ᵥ p = (fun _ => (1:ℚ)) := by
    rw [show p = _ from rfl, Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (rat_unit hD),
      Matrix.one_mulVec]
  refine ⟨hd,Set.univ,p,⟨fun j => (hp j).le,fun j hj => False.elim (hj trivial),
    solution_mulVec.mp hmul⟩,?_,hc,hmin⟩
  intro z hz
  exact (Matrix.mulVec_injective_iff.mpr
    (Matrix.linearIndependent_cols_of_det_ne_zero (rat_unit hD).ne_zero))
    ((solution_mulVec.mpr hz.2.2).trans hmul.symm)

/-- No loss in requiring a nonsingular square binary matrix and a strictly
positive inverse image. -/
theorem t_iff_inverse (hd : 0<d) (hs : 0<s) :
    t d ≤ s ↔ ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (D : J → J → ℕ), Fintype.card J ≤ s ∧ InverseRealization D d := by
  classical
  rw [t_iff hd hs]
  constructor
  · intro h
    let _ : NeZero s := ⟨hs.ne'⟩
    obtain ⟨w,hw⟩ := h.exists_ray
    obtain ⟨J,inst,hJ,B,v,hb,hv,hp⟩ := make_full (binary_incidence _) hw
    obtain ⟨hcard,g,hg⟩ := pick_rows hv hp
    rw [Fintype.card_fin] at hcard
    exact ⟨J,inst,inferInstance,hJ,fun i j => B (g i) j,hcard,
      inverse_of_ray (fun i j => hb _ _) hg (hv.square g hg) hp⟩
  rintro ⟨J,_,_,_,D,hcard,h⟩
  obtain ⟨w,hw⟩ := (h.realizes hd).exists_ray
  exact admit_ray hcard h.1 hw

theorem lcm_growth (hs : 0<s) : 2^stair s ≤ 2*denomLCM s :=
  ((ladder_iff_denomLCM hs).mpr dvd_rfl).growth (denomLCM_pos _)

lemma lcm_small (hs : 0<s) (c : ℕ) (hc : ∀ d, 0<d → d≤hcap s → d ∣ c)
    (hl : ∀ n, Ladder s n → c ∣ n) : denomLCM s = c :=
  Nat.dvd_antisymm
    ((ladder_iff_denomLCM hs).mp (fun _ hd => hc _ hd.1 (minor_theorem _ _ hs hd).le))
    (hl _ ((ladder_iff_denomLCM hs).mpr dvd_rfl))

theorem lcm_examples :
    denomLCM 1=1 ∧ denomLCM 2=1 ∧ denomLCM 3=2 ∧ denomLCM 4=6 ∧ denomLCM 5=60 ∧
      2520 ∣ denomLCM 6 := by
  refine ⟨lcm_small (by decide) _ ?_ (fun _ _ => one_dvd _),
    lcm_small (by decide) _ ?_ (fun _ _ => one_dvd _),
    lcm_small (by decide) _ ?_ (fun _ h => h.three),
    lcm_small (by decide) _ ?_ (fun _ h => h.four),
    lcm_small (by decide) _ ?_ (fun _ h => h.five),
    Ladder.six ((ladder_iff_denomLCM (s:=6) (by decide)).mpr dvd_rfl)⟩
  · intro d hd h; have := h.trans (by decide +kernel : hcap 1≤1)
    rw [show d=1 by omega]
  · intro d hd h; have := h.trans (by decide +kernel : hcap 2≤1)
    rw [show d=1 by omega]
  · intro d hd h; have := h.trans (by decide +kernel : hcap 3≤2)
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> decide
  · intro d hd h; have := h.trans (by decide +kernel : hcap 4≤3)
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl|rfl|rfl <;> decide
  · intro d hd h; have := h.trans (by decide +kernel : hcap 5≤6)
    rcases (show d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem discrepancy_minimum (hn : 297≤n) :
    (∃ d, 0<d ∧ ¬ d∣n ∧ t d = f (2*n)) ∧
      ∀ d, 0<d → ¬ d∣n → f (2*n) ≤ t d := by
  have h2 : 0<2*n := by omega
  have hmin : ∀ d, 0<d → ¬ d∣n → f (2*n) ≤ t d := by
    intro d hd hnd
    by_contra h
    have hd' := (discrepancy_test (t_spec hd).1 h2 (Or.inr (by omega))).mp (Nat.lt_of_not_ge h) d hd le_rfl
    exact hnd (Nat.dvd_of_mul_dvd_mul_left (by omega) hd')
  refine ⟨?_,hmin⟩
  by_contra hh
  apply (Nat.lt_irrefl (f (2*n)))
  apply (discrepancy_test (f_spec h2).1 h2 (Or.inr (by omega))).mpr
  intro d hd hle
  by_cases h : d∣n
  · exact Nat.mul_dvd_mul_left _ h
  · exact False.elim (hh ⟨d,hd,h,le_antisymm hle (hmin d hd h)⟩)

end DenominatorLaw
end BinaryDiscrepancy
