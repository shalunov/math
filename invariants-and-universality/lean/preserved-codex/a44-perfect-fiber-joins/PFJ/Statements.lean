import PFJ.Degrees
import Martin.Measure.Coin

/-! Exact statement map for the master file and §§3–4. Propositions used to
record goals are definitions, never axioms. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41

namespace PFJ

abbrev Inside (S : Finset Cantor) (P : Set Cantor) : Prop := (S : Set Cantor) ⊆ P

/-- Boolean operations in the image, and the GLB in the ambient degrees. -/
def Cubes (a : Degree) (k : ℕ) (P : Set Cantor) : Prop :=
  ∀ U : Finset Cantor, Inside U P → U.card = k →
    ∀ S T : Finset Cantor, S ⊆ U → T ⊆ U →
      (face a S = face a T → S = T) ∧
      face a (S ∪ T) = dj (face a S) (face a T) ∧
      Meet (face a S) (face a T) (face a (S ∩ T))

structure Witness (F : Degree → Degree) (a : Degree) (k : ℕ) (c : Degree)
    (P : Set Cantor) : Prop where
  inhabited : P.Nonempty
  perfect : Perfect P
  cubes : Cubes a k P
  small : ∀ S : Finset Cantor, Inside S P → S.card < k → F (face a S) = F a
  large : ∀ S : Finset Cantor, Inside S P → k ≤ S.card → F (face a S) = c

def J (F : Degree → Degree) (a : Degree) (k : ℕ) : Set Degree :=
  {c | ∃ P, Witness F a k c P}

def Carries (a b : Degree) (k : ℕ) (P : Set Cantor) : Prop :=
  ∀ S : Finset Cantor, Inside S P → k ≤ S.card → b ≼ face a S

def ConullAt (a : Degree) (A : Set Degree) : Prop :=
  ∀ᵐ r ∂Martin.fairCoin, dj a (actualDegree r) ∈ A

def flagBase (a b : Degree) (e : Bool) : Degree := if e then b else a
abbrev D (a b : Degree) (S : Finset Cantor) (e : Bool) := face (flagBase a b e) S
def Admissible (k : ℕ) (S : Finset Cantor) (e : Bool) : Prop := e = true ∨ S.card < k

/-- Section 3, before specializing to a degree map. -/
structure Pattern (a b : Degree) (k : ℕ) (A B : Set Degree) (P : Set Cantor) : Prop where
  inhabited : P.Nonempty
  perfect : Perfect P
  lower : ∀ S : Finset Cantor, Inside S P → S.Nonempty → S.card < k → face a S ∈ A
  upper : ∀ S : Finset Cantor, Inside S P → S.Nonempty → face b S ∈ B
  carries : Carries a b k P
  meets : ∀ (S T : Finset Cantor) (e f : Bool), Inside S P → Inside T P →
    Admissible k S e → Admissible k T f →
    Meet (D a b S e) (D a b T f) (D a b (S ∩ T) (e && f))
  separates : ∀ (T : Finset Cantor), Inside T P → ∀ x ∈ P, x ∉ T → ¬ actualDegree x ≼ face b T

def FamilyTheorem : Prop :=
  ∀ (a b : Degree), a ≼ b → ∀ k : ℕ, 2 ≤ k →
    ∀ A B : Set Degree, DBorel A → DBorel B → ConullAt a A → ConullAt b B →
    ∃ P, Pattern a b k A B P

def Stable (F : Degree → Degree) (a : Degree) : Prop := ConullAt a {d | F d = F a}
def Bound (F : Degree → Degree) (s : Degree) : Prop :=
  ∀ x, s ≼ x → ∀ z, z ≼ x → z ≼ F x → z ≼ s
def Escapes (F : Degree → Degree) (a : Degree) : Prop :=
  ∀ b, dj a (F a) ≼ b → Inc (F b) (F a)

def Realizes (F : Degree → Degree) (a : Degree) : Prop :=
  ∀ b, a ≼ b → ∀ k : ℕ, 2 ≤ k → ∃ P, Witness F a k (F b) P ∧ Carries a b k P

def ExactImage (F : Degree → Degree) (a : Degree) : Prop :=
  ∀ k : ℕ, 2 ≤ k → J F a k = F '' cone a

def PerfectOutputs (F : Degree → Degree) (a : Degree) : Prop :=
  ∃ P : Set Cantor, P.Nonempty ∧ Perfect P ∧
    (∀ x ∈ P, Inc (actualDegree x) (F a) ∧ ∀ k : ℕ, 2 ≤ k → actualDegree x ∈ J F a k) ∧
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Inc (actualDegree x) (actualDegree y)

def Good (F : Degree → Degree) (a : Degree) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ {c ∈ J F a k | Inc c (F a)}.Countable

def CofinalGood (F : Degree → Degree) : Prop := ∀ s, ∃ a, s ≼ a ∧ Good F a

def ImageTheorem : Prop :=
  ∀ f : Cantor → Cantor, Measurable f → Inv f → ¬ DomCone (induced f) →
    OnCone fun a => Realizes (induced f) a ∧ ExactImage (induced f) a

def IncomparableTheorem : Prop :=
  ∀ f : Cantor → Cantor, Measurable f → Inv f → ¬ DomCone (induced f) →
    ¬ ConstCone (induced f) → OnCone (PerfectOutputs (induced f))

def Target : Prop :=
  ∀ f : Cantor → Cantor, Measurable f → Inv f →
    CofinalGood (induced f) → ConstCone (induced f) ∨ DomCone (induced f)


/-- Edition XII, A.4.4. A single cone for all thresholds. The perfect
output set is independent of k. The final two clauses include constancy. -/
def EditionXII : Prop :=
  ∀ f : Cantor → Cantor, Measurable f → Inv f →
    let F := induced f
    (OnCone fun a =>
      (DomCone F → ∀ k : ℕ, 2 ≤ k → J F a k = ∅) ∧
      (ConstCone F → ∀ k : ℕ, 2 ≤ k → J F a k = {F a}) ∧
      (¬ DomCone F → ¬ ConstCone F → ExactImage F a ∧ Realizes F a ∧ PerfectOutputs F a)) ∧
    (¬ DomCone F → OnCone fun a => ExactImage F a ∧ Realizes F a) ∧
    (CofinalGood F → ConstCone F ∨ DomCone F)

end PFJ
