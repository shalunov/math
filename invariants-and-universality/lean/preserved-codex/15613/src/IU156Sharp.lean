module
public import IU156SemigroupPositive
public import IU156SemigroupNegative
public import IU156Rings
public import IU156Counting

@[expose] public section
open scoped Cardinal Classical
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

/- Theorem 15.6.1, p. 297. For multiplicative reducts count all semigroup
presentations and then apply the proved lower bound to that family. -/
abbrev MultiplicativeFamily :=
  ∀ (I : Type u) (H : I → Type u) [∀ i, Semigroup (H i)], Prop

def Sharp (c d : Cardinal.{u}) (C : MultiplicativeFamily.{u}) : Prop :=
  (∀ (I : Type u) (H : I → Type u) [∀ i, Semigroup (H i)],
    (∀ i, Cardinal.mk (H i) ≤ c) → C I H → 2 ^ d ≤ Cardinal.mk I) ∧
  ((2 : Cardinal.{u}) ^ c = 2 ^ d → ∃ (I : Type u) (H : I → Type u) (inst : ∀ i, Semigroup (H i)),
    letI := inst
    Cardinal.mk I = 2 ^ d ∧ (∀ i, Cardinal.mk (H i) ≤ c) ∧ C I H)

theorem count_sharp {c d : Cardinal.{u}} (hc : ℵ₀ ≤ c) (C : MultiplicativeFamily.{u})
    (hlo : ∀ (I : Type u) (H : I → Type u) [∀ i, Semigroup (H i)],
      (∀ i, Cardinal.mk (H i) ≤ c) → C I H → 2 ^ d ≤ Cardinal.mk I)
    (hcov : ∀ (I : Type u) (H : I → Type u) [∀ i, Semigroup (H i)],
      (∀ (S : Type u) [Semigroup S], Cardinal.mk S ≤ c →
        ∃ i, ∃ e : S ↪ H i, ∀ x y, e (x * y) = e x * e y) → C I H) :
    Sharp c d C := by
  refine ⟨hlo,fun h => ?_⟩
  obtain ⟨I,H,inst,hI,hH,hall⟩ := semigroup_count hc
  have hC := hcov I H hall
  exact ⟨I,H,inst,le_antisymm (hI.trans_eq h) (hlo I H hH hC),hH,hC⟩

def HypothesisA (c : Cardinal.{u}) : Prop :=
  c ^ ℵ₀ = c ∧ ∃ H : IU.Root.Packing.Array 2 c (Slot c),
    ∀ A : IU.Root.Packing.Array 2 c (Slot c), ArrayReceives A H

def HypothesisB (c d : Cardinal.{u}) : Prop :=
  ℵ₀ ≤ d ∧ d < c ∧ c < 2 ^ d ∧ Nonempty (IntervalLadderSystem c d)

variable {c d : Cardinal.{u}}

def SemiCover  (c : Cardinal.{u}) (E : Set (Word × Word)) :
    MultiplicativeFamily.{u} :=
  fun _ H _ => ∀ (A : Type u) [SemigroupWithZero A],
    Cardinal.mk A ≤ c → Models E A →
    ∃ i, ∃ e : A ↪ H i, ∀ x y, e (x * y) = e x * e y

theorem semi_negative_sharp (hc : c.IsRegular) (huc : ℵ₀ < c) (hB : HypothesisB c d)
     {E : Set (Word × Word)} {A : Type u} [SemigroupWithZero A]
    (hA : Models E A) (a z b : A) (hne : a * z * b ≠ 0) :
    Sharp c d (SemiCover c E) := by
  obtain ⟨hd,hdc,hlarge,⟨L⟩⟩ := hB
  exact count_sharp hc.1 _ (fun _ H _ => semigroup_negative hc huc hd hdc hlarge L hA a z b hne H)
    (fun _ _ _ h A _ ht _ => h A ht)


def RingCover  (c : Cardinal.{u}) (E : Set (RingWord × RingWord)) :
    MultiplicativeFamily.{u} :=
  fun _ H _ => ∀ (A : Type u) [NonUnitalRing A],
    Cardinal.mk A ≤ c → RingModels E A →
    ∃ i, ∃ e : A ↪ H i, ∀ x y, e (x * y) = e x * e y

theorem ring_negative_sharp (hc : c.IsRegular) (huc : ℵ₀ < c) (hB : HypothesisB c d)
     {E : Set (RingWord × RingWord)} {A : Type u} [NonUnitalRing A]
    (hA : RingModels E A) (a z b : A) (hne : a * z * b ≠ 0) :
    Sharp c d (RingCover c E) := by
  obtain ⟨hd,hdc,hlarge,⟨L⟩⟩ := hB
  exact count_sharp hc.1 _ (fun _ H _ => ring_lower hc huc hd hdc hlarge L hA a z b hne H)
    (fun _ _ _ h A _ ht _ => h A ht)


def AlgebraCover {K : Type u} [Field K] (c : Cardinal.{u}) (E : Set (AdditiveWord K × AdditiveWord K)) :
    MultiplicativeFamily.{u} :=
  fun _ H _ => ∀ (A : Type u) [NonUnitalRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A],
    Cardinal.mk A ≤ c → AlgebraModels K E A →
    ∃ i, ∃ e : A ↪ H i, ∀ x y, e (x * y) = e x * e y

theorem algebra_negative_sharp (hc : c.IsRegular) (huc : ℵ₀ < c) (hB : HypothesisB c d)
    {K : Type u} [Field K] (hK : Cardinal.mk K ≤ c) {E : Set (AdditiveWord K × AdditiveWord K)} {A : Type u} [NonUnitalRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : AlgebraModels K E A) (a z b : A) (hne : a * z * b ≠ 0) :
    Sharp c d (AlgebraCover c E) := by
  obtain ⟨hd,hdc,hlarge,⟨L⟩⟩ := hB
  exact count_sharp hc.1 _ (fun _ H _ => algebra_lower hc huc hd hdc hlarge L hK hA a z b hne H)
    (fun _ _ _ h A _ _ _ _ ht _ => h A ht)

def TripleLaw (E : Set (Word × Word)) : Prop :=
  ∀ (S : Type u) [SemigroupWithZero S], Models E S → ∀ x y z : S, x * y * z = 0

/-- Theorem 15.6.1, all statements of the semigroup-with-zero row. -/
theorem semigroup_boundary (hc : c.IsRegular) (huc : ℵ₀ < c) (E : Set (Word × Word)) :
    (TripleLaw.{u} E → HypothesisA c →
      ∃ (T : Type u) (inst : SemigroupWithZero T), letI := inst
        Cardinal.mk T ≤ c ∧ Models E T ∧ ∀ (S : Type u) [SemigroupWithZero S],
          Cardinal.mk S ≤ c → Models E S → ∃ f : S ↪ T,
            f 0 = 0 ∧ ∀ x y, f (x * y) = f x * f y) ∧
    (¬ TripleLaw.{u} E → ∀ d, HypothesisB c d → Sharp c d (SemiCover c E)) := by
  refine ⟨fun h hA => semigroup_positive hc.1 hA.2 E h, ?_⟩
  intro h d hB
  unfold TripleLaw at h
  push Not at h
  obtain ⟨A,inst,hA,a,z,b,hne⟩ := h
  exact semi_negative_sharp hc huc hB hA a z b hne

#print axioms ring_negative_sharp
#print axioms algebra_negative_sharp
#print axioms semigroup_boundary
end
end IU.Root.Ch17.JointGroups.Boundary
