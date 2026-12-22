module
public import ResidueQuotient14
@[expose] public section
noncomputable section
open Set Matrix Module
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {n k r m : ℕ} {L : Type} [Field L] [Algebra ℂ L]
variable {z : Fin n → L} {x : Fin r → L} {D : Rows n r} {S : Rows r n} {b : Vec n}

theorem vec_fieldSum (a : Row m) (A : Rows m n) (w : Fin n → L) :
    fieldSum (a ᵥ* A) w = fieldSum a (fieldMap A w) := by
  simp only [fieldSum,fieldMap,Matrix.vecMul,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem row_restore (h : ResidueSplit z x D S b) (a : Row n) :
    fieldSum a z = algebraMap ℂ L (lin a b) + fieldSum (a ᵥ* D) x := by
  rw [vec_fieldSum]
  simp only [fieldSum,lin,map_sum,map_mul,map_intCast,fieldMap]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← h.rep i,mul_add]
  rfl

theorem horizontal_data (h : ResidueSplit z x D S b) (A : Rows k n) (u : Vec k)
    (hz : fieldMap A z = fun i => algebraMap ℂ L (u i)) : A*D=0 ∧ addMap A b = u := by
  have eqn (i : Fin k) : algebraMap ℂ L (lin (A i) b) + fieldSum ((A i) ᵥ* D) x = algebraMap ℂ L (u i) :=
    (row_restore h _).symm.trans (congrFun hz i)
  have zero (i : Fin k) : (A i) ᵥ* D = 0 := by
    apply h.free _ (u i-lin (A i) b)
    rw [map_sub]
    linear_combination eqn i
  constructor
  · ext i j
    exact congrFun (zero i) j
  · funext i
    apply (algebraMap ℂ L).injective
    have ee := eqn i
    simpa [zero,fieldSum,addMap] using ee

theorem residue_dim_le (h : ResidueSplit z x D S b) {A : Rows k n} (hs : Sat A) (he : A*D = 0) : r ≤ n-k := by
  have hz (a : Row r) : D.mulVecLin a ∈ LinearMap.ker A.mulVecLin := by
    change (A.mulVecLin.comp D.mulVecLin) a = 0
    rw [← Matrix.mulVecLin_mul,he]
    simp
  let g := D.mulVecLin.codRestrict (LinearMap.ker A.mulVecLin) hz
  have hi : Function.Injective g := by
    intro v w eq
    have eq' : (S.mulVecLin.comp D.mulVecLin) v = (S.mulVecLin.comp D.mulVecLin) w :=
      congrArg S.mulVecLin (congrArg Subtype.val eq)
    rwa [← Matrix.mulVecLin_mul,h.id,Matrix.mulVecLin_one] at eq'
  have hl := LinearMap.finrank_le_finrank_of_injective (f := g) hi
  have ht := A.mulVecLin.finrank_range_add_finrank_ker
  have surj : Function.Surjective A.mulVecLin := Matrix.mulVec_surjective_iff_exists_right_inverse.mpr hs
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at ht
  simp only [finrank_pi,Fintype.card_fin] at hl ht
  omega

def cosetRows (C : Rows m n) (D : Rows n r) : RowZ m →+ RowZ r := (C*D).vecMulLinear.toAddMonoidHom

theorem fast_left (A : Rows k n) (B : Rows n k) (C : Rows m n) (D₀ : Rows n m)
    (block : B*A+D₀*C=1) (ad : A*D=0) : D₀*(C*D)=D := by
  have ee := congrArg (fun T : Rows n n => T * D) block
  simpa only [Matrix.add_mul,Matrix.mul_assoc,ad,Matrix.mul_zero,zero_add,Matrix.one_mul] using ee

theorem cosetRows_surj (h : ResidueSplit z x D S b) (C : Rows m n) (D₀ : Rows n m)
    (left : D₀*(C*D)=D) : Function.Surjective (cosetRows C D) := by
  intro a
  refine ⟨(a ᵥ* S) ᵥ* D₀,?_⟩
  change ((a ᵥ* S) ᵥ* D₀) ᵥ* (C*D) = a
  rw [Matrix.vecMul_vecMul,left,Matrix.vecMul_vecMul,h.id,Matrix.vecMul_one]

theorem cosetRows_full (h : ResidueSplit z x D S b) (C : Rows m n) (D₀ : Rows n m)
    (left : D₀*(C*D)=D) : FullQ (LinearMap.range (cosetRows C D).toIntLinearMap) := by
  intro a
  obtain ⟨v,hv⟩ := cosetRows_surj h C D₀ left a
  exact ⟨1,one_ne_zero,v,by simpa using hv⟩

def ShortNonconstant (C : Rows m n) (z : Fin n → L) (M : ℕ) : Prop :=
  ∀ a : RowZ m, a ≠ 0 → (∀ i, |a i| ≤ (M:ℤ)) → ∀ c : ℂ, fieldSum (a ᵥ* C) z ≠ algebraMap ℂ L c

theorem cosetRows_short (h : ResidueSplit z x D S b) (C : Rows m n) {M : ℕ} (surv : ShortNonconstant C z M) :
    ∀ a : RowZ m, cosetRows C D a=0 → (∀ i, |a i|≤(M:ℤ)) → a=0 := by
  intro a ha hh
  by_contra hn
  apply surv a hn hh (lin (a ᵥ* C) b)
  rw [row_restore h,Matrix.vecMul_vecMul]
  change _ + fieldSum (cosetRows C D a) x = _
  simp [ha,fieldSum]

theorem residue_positive (hm : 0<m) (hM : 1≤M) (C : Rows m n) (h : ResidueSplit z x D S b)
    (surv : ShortNonconstant C z M) : 0<r := by
  by_contra! hz
  obtain rfl : r = 0 := by omega
  let i : Fin m := ⟨0,hm⟩
  have bound (j : Fin m) : |standardUnit i j| ≤ (M:ℤ) := by
    by_cases he : j=i <;> simp [standardUnit,Pi.single_apply,he,eq_comm] <;> omega
  have e := cosetRows_short h C surv (standardUnit i) (Subsingleton.elim _ _) bound
  simpa [standardUnit] using congrFun e i
end EAC.ResultI.Count.HP.Path.Relative
end
