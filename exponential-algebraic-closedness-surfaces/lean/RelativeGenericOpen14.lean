module
public import RelativeGenericEquation14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {K : Type} [Field K] [Algebra ℂ K] {n k m : ℕ}
    {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}

abbrev slowRing (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) :=
  Algebra.adjoin ℂ (range (slowTuple q A))

/-- The one-sided complementary lattice is automatically a full unimodular
    coordinate change: both cross blocks vanish. -/
theorem complement_blocks (A : Rows k n) (B : Rows n k) (C : Rows m n) (D : Rows n m)
    (dims : k+m=n) (he : B*A+D*C=1) : A*B=1 ∧ A*D=0 ∧ C*B=0 ∧ C*D=1 := by
  classical
  let U : Matrix (Fin k ⊕ Fin m) (Fin n) ℤ := Sum.elim A C
  let T : Matrix (Fin n) (Fin k ⊕ Fin m) ℤ := fun i => Sum.elim (B i) (D i)
  have e : T*U=1 := by
    rw [← he]
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_sum_type]
    rfl
  have dims' : Fintype.card (Fin n) = Fintype.card (Fin k ⊕ Fin m) := by simpa using dims.symm
  have inv := (Matrix.mul_eq_one_comm_of_equiv (A := T) (B := U) (Fintype.card_eq.mp dims').some).mp e
  have blk (i j : Fin k ⊕ Fin m) : (∑ l, U i l*T l j) = (1 : Matrix _ _ ℤ) i j := congrFun (congrFun inv i) j
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j
  · simpa [U,T,Matrix.mul_apply,Matrix.one_apply,Sum.elim] using blk (.inl i) (.inl j)
  · simpa [U,T,Matrix.mul_apply,Matrix.one_apply,Sum.elim] using blk (.inl i) (.inr j)
  · simpa [U,T,Matrix.mul_apply,Matrix.one_apply,Sum.elim] using blk (.inr i) (.inl j)
  · simpa [U,T,Matrix.mul_apply,Matrix.one_apply,Sum.elim] using blk (.inr i) (.inr j)

theorem generic_open_model (hq : Generic V q) (hc : ClosedG V) (fold : Fold V)
    (A : Rows k n) (sat : Sat A)
    (lo : AtLeast V (EAC.joint A) (k+1)) (hi : ¬AtLeast V (EAC.joint A) (k+2))
    (P : MvPolynomial (Coord n) ℂ) (hne : ∃ p ∈ V, eval (coords p) P ≠ 0) :
    ∃ (m : ℕ), k+m=n ∧ ∃ (B : Rows n k) (C : Rows m n) (D : Rows n m),
      B*A+D*C=1 ∧ (A*B=1 ∧ A*D=0 ∧ C*B=0 ∧ C*D=1) ∧ ∃ F E : LaurentRing (slowField q A) m,
      Irreducible F ∧ ¬F ∣ E ∧
      E = aeval (inverseCoordinates q A B D) P ∧
      (∀ G, relativeEval hq hc A C G = 0 ↔ F ∣ G) ∧
      (∀ Q : MvPolynomial (Coord n) ℂ, F ∣ aeval (inverseCoordinates q A B D) Q ↔
        ∀ p ∈ V, eval (coords p) Q = 0) ∧
      IsFractionRing (slowRing q A) (slowField q A) := by
  classical
  obtain ⟨m,hr,B,D,C,split⟩ := complement sat
  obtain ⟨F,hF,e⟩ := generic_relative_equation hq hc fold A B C D split hr lo hi
  let ξ := inverseCoordinates q A B D
  let φ := ((totalField q).val).comp ((relativeEval hq hc A C).restrictScalars ℂ)
  have inj : Function.Injective (totalField q).val := Subtype.val_injective
  have comp (Q : MvPolynomial (Coord n) ℂ) :
      φ (aeval ξ Q) = q (fun p => eval (coords p) Q) := by
    rw [comp_aeval_apply,q_eval]
    congr 2
    funext i
    change (totalField q).val (relativeEval hq hc A C (inverseCoordinates q A B D i)) = _
    rw [inverseCoordinates_eq hq hc A B C D split]
    rfl
  have test (Q : MvPolynomial (Coord n) ℂ) :
      F ∣ aeval ξ Q ↔ ∀ p ∈ V, eval (coords p) Q = 0 := by
    rw [← e]
    rw [← inj.eq_iff, map_zero]
    change φ (aeval ξ Q) = 0 ↔ _
    rw [comp]
    exact ⟨hq.2 _ (poly_eval Q),hq.1 _⟩
  exact ⟨m,hr,B,C,D,split,complement_blocks A B C D hr split,F,aeval ξ P,hF.irreducible,
    fun h => hne.elim (fun p hv => hv.2 (test P |>.mp h p hv.1)),rfl,e,test,inferInstance⟩

end EAC.ResultI.Count.HP.Path.Relative
end
