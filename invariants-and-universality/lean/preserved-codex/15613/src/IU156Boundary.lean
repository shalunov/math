module
public import IU156GroupBoundary
public import IU156LieBoundary
public import IU156RingBoundary

/-! Theorem 15.6.1, The boundary at three (p. 297).
The order of the clauses is the order of the printed table, with
the ring and field-algebra versions of the third row separated. -/
@[expose] public section
open scoped Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary

theorem boundary_at_three {c : Cardinal.{u}} (hc : c.IsRegular) (huc : ℵ₀ < c) :
    (∀ (E : Set (GroupWord × GroupWord)),
      (GroupLaw.{u} E → HypothesisA c →
        ∃ (B : Type u) (_ : Group B), Cardinal.mk B ≤ c ∧ GroupModels E B ∧
          ∀ (A : Type u) [Group A], Cardinal.mk A ≤ c → GroupModels E A →
            ∃ e : A →* B, Function.Injective e) ∧
      (¬ GroupLaw.{u} E → ∀ d, HypothesisB c d → GroupSharp c d E)) ∧
    (∀ (K : Type u) [Field K], Cardinal.mk K ≤ c →
      ∀ E : Set (AdditiveWord K × AdditiveWord K),
      (LieLaw E → HypothesisA c →
        ∃ (B : Type u) (_ : LieRing B) (_ : LieAlgebra K B),
          Cardinal.mk B ≤ c ∧ LieModels E B ∧
            ∀ (A : Type u) [LieRing A] [LieAlgebra K A],
              Cardinal.mk A ≤ c → LieModels E A →
              ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, e ⁅x,y⁆ = ⁅e x,e y⁆) ∧
      (¬ LieLaw E → ∀ d, HypothesisB c d → LieSharp c d E)) ∧
    (∀ (E : Set (RingWord × RingWord)),
      (RingLaw.{u} E → HypothesisA c → RingHost c E) ∧
      (¬ RingLaw.{u} E → ∀ d, HypothesisB c d → Sharp c d (RingCover c E))) ∧
    (∀ (K : Type u) [Field K], Cardinal.mk K ≤ c →
      ∀ E : Set (AdditiveWord K × AdditiveWord K),
      (AlgebraLaw E → HypothesisA c →
        ∃ (B : Type u) (_ : NonUnitalRing B) (_ : Module K B)
          (_ : IsScalarTower K B B) (_ : SMulCommClass K B B),
          Cardinal.mk B ≤ c ∧ AlgebraModels K E B ∧
            ∀ (A : Type u) [NonUnitalRing A] [Module K A]
              [IsScalarTower K A A] [SMulCommClass K A A],
              Cardinal.mk A ≤ c → AlgebraModels K E A →
              ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, e (x * y) = e x * e y) ∧
      (¬ AlgebraLaw E → ∀ d, HypothesisB c d → Sharp c d (AlgebraCover c E))) ∧
    (∀ (E : Set (Word × Word)),
      (TripleLaw.{u} E → HypothesisA c →
        ∃ (T : Type u) (inst : SemigroupWithZero T), letI := inst
          Cardinal.mk T ≤ c ∧ Models E T ∧ ∀ (S : Type u) [SemigroupWithZero S],
            Cardinal.mk S ≤ c → Models E S → ∃ f : S ↪ T,
              f 0 = 0 ∧ ∀ x y, f (x * y) = f x * f y) ∧
      (¬ TripleLaw.{u} E → ∀ d, HypothesisB c d → Sharp c d (SemiCover c E))) :=
  ⟨fun E => group_boundary E hc huc,
   fun _ _ hK E => lie_boundary E hc huc hK,
   fun E => ring_boundary E hc huc,
   fun _ _ hK E => algebra_boundary E hc huc hK,
   semigroup_boundary hc huc⟩

#print axioms boundary_at_three
end IU.Root.Ch17.JointGroups.Boundary
