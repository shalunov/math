import IU843
import LocalGame843

open Set Function MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests

#check @IU843.bounding_on_full_classes
#check @IU843.bounding_of_countable_fibers
#check @IU843.LocalGame.transport
#print axioms IU843.bounding_on_full_classes
#print axioms IU843.bounding_of_countable_fibers
#print axioms IU843.LocalGame.transport
#print axioms printed_bounding_on_full_classes_8_4_3

-- Compare the entire interface, including its original universe and all binders.
universe u
example : ∀ {Y : Type u} (q : Tape → QuotientCarrier Y), Surjective q →
    (∀ y, (q ⁻¹' {y}).Countable) →
    ∀ (τ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure τ],
    NoRawHit q τ → ∀ {A : Set Tape} (g : A → Baire), Continuous g →
    ∃ h : Baire, ClassSmall q τ
      (Subtype.val '' {t : A | ¬ BaireEventuallyBelow (g t) h}) :=
  @IU843.bounding_on_full_classes

-- Expand the two output predicates and the test quantifiers in the target.
example {Y : Type u} (q : Tape → QuotientCarrier Y) (hq : Surjective q)
    (hc : ∀ y, (q ⁻¹' {y}).Countable) (τ : Measure (QuotientCarrier Y))
    [IsProbabilityMeasure τ]
    (h0 : ∀ N : RawHitTest, ∀ᵐ r ∂InvariantsUniversality.JPCube.fairHaar,
      τ (q '' {t | (r,t) ∈ ⋂ n, N.levels n}) = 0)
    {A : Set Tape} (g : A → (ℕ → ℕ)) (hg : Continuous g) :
    ∃ h : ℕ → ℕ, τ (q '' (Subtype.val '' {t : A |
      ¬ (∀ᶠ n in Filter.atTop, g t n ≤ h n)})) = 0 :=
  IU843.bounding_on_full_classes q hq hc τ h0 g hg

-- A single instance, without global determinacy, runs the imported proof.
example {Y : Type u} (q : Tape → QuotientCarrier Y) (hq : Surjective q)
    (hc : ∀ y, (q ⁻¹' {y}).Countable) (τ : Measure (QuotientCarrier Y))
    [IsProbabilityMeasure τ] (h0 : NoRawHit q τ) {A : Set Tape} (g : A → Baire)
    (hg : Continuous g)
    (dl : IU843.LocalGame.Determined
      (IU843.LocalGame.payoff (fun T => LargeRead q τ g (PathBody T)))) :
    ∃ h : Baire, ClassSmall q τ
      (Subtype.val '' {t : A | ¬ BaireEventuallyBelow (g t) h}) :=
  printed_bounding_on_full_classes_8_4_3 q hq hc τ h0 g hg
    (IU843.LocalGame.transport _ dl)
