import PFJ.Main

/-! Explicit quantifier check for the numbered statement and its two
most sensitive ingredients. These commands introduce no declarations. -/
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41 PFJ
open scoped Classical
#print ActualTuringLe
#print actualDegreeSetoid
#print actualDegree
#print PFJ.Below
#check PFJ.below_real
#print PFJ.Inv
#print PFJ.induced
#check PFJ.induced_real
#check PFJ.face_below
#print PFJ.Meet
#print PFJ.Cubes
#print PFJ.Witness
#print PFJ.J
#print PFJ.Carries
#print PFJ.ConullAt
#print PFJ.Pattern
#check PFJ.Tree.family_high
#print PFJ.Good
#print PFJ.PerfectOutputs
#print PFJ.EditionXII
#check (PFJ.edition_xii_A_4_4 :
  ∀ f : Cantor → Cantor, Measurable f →
    (∀ x y, actualDegree x = actualDegree y → actualDegree (f x) = actualDegree (f y)) →
      let F := induced f
      (∃ u, ∀ a, u ≼ a →
        (DomCone F → ∀ k : ℕ, 2 ≤ k → J F a k = ∅) ∧
        (ConstCone F → ∀ k : ℕ, 2 ≤ k → J F a k = {F a}) ∧
        (¬ DomCone F → ¬ ConstCone F →
          (∀ k : ℕ, 2 ≤ k → J F a k = F '' {b | a ≼ b}) ∧
          (∀ b, a ≼ b → ∀ k : ℕ, 2 ≤ k → ∃ P, Witness F a k (F b) P ∧ Carries a b k P) ∧
          ∃ Q : Set Cantor, Q.Nonempty ∧ Perfect Q ∧
            (∀ x ∈ Q, Inc (actualDegree x) (F a) ∧ ∀ k : ℕ, 2 ≤ k → actualDegree x ∈ J F a k) ∧
            ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Inc (actualDegree x) (actualDegree y))) ∧
      (¬ DomCone F → ∃ u, ∀ a, u ≼ a →
        (∀ k : ℕ, 2 ≤ k → J F a k = F '' {b | a ≼ b}) ∧
        ∀ b, a ≼ b → ∀ k : ℕ, 2 ≤ k →
          ∃ P, Witness F a k (F b) P ∧ ∀ S : Finset Cantor, (S : Set Cantor) ⊆ P →
            k ≤ S.card → b ≼ face a S) ∧
      ((∀ u, ∃ a, u ≼ a ∧ ∃ k : ℕ, 2 ≤ k ∧
          {c ∈ J F a k | ¬ c ≼ F a ∧ ¬ F a ≼ c}.Countable) →
        (∃ c u, ∀ a, u ≼ a → F a = c) ∨ (∃ u, ∀ a, u ≼ a → a ≼ F a)))
#print axioms PFJ.edition_xii_A_4_4
