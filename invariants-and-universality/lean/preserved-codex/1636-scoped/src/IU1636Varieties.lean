module
public import IU156Boundary

/-! Algebraic coexistence in §16.3.6. Each cost set counts arbitrary ambient
hosts in the indicated reduct. Its least element includes an attained cover. -/

@[expose] public section
set_option autoImplicit false
open scoped Cardinal commutatorElement
open IU.Root.Ch17.JointGroups.Boundary

universe u
namespace IU.Model1636

/-- Hosts may be arbitrary groups. -/
def groupCosts (c : Cardinal.{u}) (E : Set (GroupWord × GroupWord)) : Set Cardinal.{u} :=
  {κ | ∃ (I : Type u) (Y : I → Type u) (inst : ∀ i, Group (Y i)), letI := inst
    Cardinal.mk I = κ ∧ (∀ i, Cardinal.mk (Y i) ≤ c) ∧ GroupCover c E Y}

/-- The ambient Lie rings and their embeddings require no field action. -/
def lieCosts {K : Type u} [Field K] (c : Cardinal.{u})
    (E : Set (AdditiveWord K × AdditiveWord K)) : Set Cardinal.{u} :=
  {κ | ∃ (I : Type u) (Y : I → Type u) (inst : ∀ i, LieRing (Y i)), letI := inst
    Cardinal.mk I = κ ∧ (∀ i, Cardinal.mk (Y i) ≤ c) ∧ LieCover c E Y}

/-- Ring, algebra and zero-semigroup guests retain only multiplication
for these embeddings. The host semigroups need no distinguished zero. -/
def semigroupCosts (c : Cardinal.{u}) (C : MultiplicativeFamily.{u}) : Set Cardinal.{u} :=
  {κ | ∃ (I : Type u) (Y : I → Type u) (inst : ∀ i, Semigroup (Y i)), letI := inst
    Cardinal.mk I = κ ∧ (∀ i, Cardinal.mk (Y i) ≤ c) ∧ C I Y}

/-- The five cases of §15.6.1 at one common pair of bounds. Positive hosts
satisfy the original equations. Failure of the law gives the same exact
minimum θ even when hosts may be arbitrary structures of the reduct. -/
def Varieties (c θ : Cardinal.{u}) : Prop :=
  (∀ E : Set (GroupWord × GroupWord),
    (GroupLaw.{u} E →
      ∃ (B : Type u) (_ : Group B), Cardinal.mk B ≤ c ∧ GroupModels E B ∧
        ∀ (A : Type u) [Group A], Cardinal.mk A ≤ c → GroupModels E A →
          ∃ e : A →* B, Function.Injective e) ∧
    (¬ GroupLaw.{u} E → IsLeast (groupCosts c E) θ)) ∧
  (∀ (K : Type u) [Field K], Cardinal.mk K ≤ c →
    ∀ E : Set (AdditiveWord K × AdditiveWord K),
    (LieLaw E →
      ∃ (B : Type u) (_ : LieRing B) (_ : LieAlgebra K B),
        Cardinal.mk B ≤ c ∧ LieModels E B ∧
          ∀ (A : Type u) [LieRing A] [LieAlgebra K A],
            Cardinal.mk A ≤ c → LieModels E A →
            ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, e ⁅x,y⁆ = ⁅e x,e y⁆) ∧
    (¬ LieLaw E → IsLeast (lieCosts c E) θ)) ∧
  (∀ E : Set (RingWord × RingWord),
    (RingLaw.{u} E → RingHost c E) ∧
    (¬ RingLaw.{u} E → IsLeast (semigroupCosts c (RingCover c E)) θ)) ∧
  (∀ (K : Type u) [Field K], Cardinal.mk K ≤ c →
    ∀ E : Set (AdditiveWord K × AdditiveWord K),
    (AlgebraLaw E →
      ∃ (B : Type u) (_ : NonUnitalRing B) (_ : Module K B)
        (_ : IsScalarTower K B B) (_ : SMulCommClass K B B),
        Cardinal.mk B ≤ c ∧ AlgebraModels K E B ∧
          ∀ (A : Type u) [NonUnitalRing A] [Module K A]
            [IsScalarTower K A A] [SMulCommClass K A A],
            Cardinal.mk A ≤ c → AlgebraModels K E A →
            ∃ e : A →ₗ[K] B, Function.Injective e ∧ ∀ x y, e (x * y) = e x * e y) ∧
    (¬ AlgebraLaw E → IsLeast (semigroupCosts c (AlgebraCover c E)) θ)) ∧
  (∀ E : Set (Word × Word),
    (TripleLaw.{u} E →
      ∃ (T : Type u) (inst : SemigroupWithZero T), letI := inst
        Cardinal.mk T ≤ c ∧ Models E T ∧ ∀ (S : Type u) [SemigroupWithZero S],
          Cardinal.mk S ≤ c → Models E S → ∃ f : S ↪ T,
            f 0 = 0 ∧ ∀ x y, f (x * y) = f x * f y) ∧
    (¬ TripleLaw.{u} E → IsLeast (semigroupCosts c (SemiCover c E)) θ))

/-- Specialize the original sharp bounds and exhibit the attaining families
using the common value of the two powers. -/
theorem varieties_of_data {c d θ : Cardinal.{u}} (hc : c.IsRegular) (huc : ℵ₀ < c)
    (ha : HypothesisA c) (hb : HypothesisB c d) (hd : 2 ^ d = θ) (hp : 2 ^ c = θ) :
    Varieties c θ := by
  have he := hp.trans hd.symm
  rw [← hd]
  have mul_exact {C : MultiplicativeFamily.{u}} (h : Sharp c d C) :
      IsLeast (semigroupCosts c C) (2 ^ d) := by
    refine ⟨h.2 he, ?_⟩
    rintro κ ⟨I, Y, inst, hI, hY, hcov⟩
    let := inst
    exact (h.1 I Y hY hcov).trans_eq hI
  obtain ⟨groups, lies, rings, algebras, semis⟩ := boundary_at_three hc huc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E
    refine ⟨fun hl => (groups E).1 hl ha, fun hn => ?_⟩
    have h := (groups E).2 hn d hb
    refine ⟨h.2 he, ?_⟩
    rintro κ ⟨I, Y, inst, hI, hY, hcov⟩
    let := inst
    exact (h.1 I Y hY hcov).trans_eq hI
  · intro K _ hK E
    have t := lies K hK E
    refine ⟨fun hl => t.1 hl ha, fun hn => ?_⟩
    have h := t.2 hn d hb
    refine ⟨h.2 he, ?_⟩
    rintro κ ⟨I, Y, inst, hI, hY, hcov⟩
    let := inst
    exact (h.1 I Y hY hcov).trans_eq hI
  · intro E
    exact ⟨fun hl => (rings E).1 hl ha, fun hn => mul_exact ((rings E).2 hn d hb)⟩
  · intro K _ hK E
    have t := algebras K hK E
    exact ⟨fun hl => t.1 hl ha, fun hn => mul_exact (t.2 hn d hb)⟩
  · intro E
    exact ⟨fun hl => (semis E).1 hl ha, fun hn => mul_exact ((semis E).2 hn d hb)⟩

#print axioms varieties_of_data
end IU.Model1636
