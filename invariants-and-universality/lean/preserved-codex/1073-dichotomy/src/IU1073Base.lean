import IUPrintedDegreeLaws855Fused

/-! §10.7.3. The interface of the preceding corollary and the three literal predicates. -/

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)

def ContainsCone (A : Set Cantor) : Prop :=
  ∃ b, ∀ x, physicalTapeReducesTo b x → x ∈ A

def ThinOnCone {Y : Type} (f : Cantor → Y) : Prop :=
  ∃ b, ∀ y, {x | physicalTapeReducesTo b x ∧ f x = y}.Countable

def StableAt {Y : Type} (F : Y → Y → Prop) (f : Cantor → Y) (x : Cantor) : Prop :=
  ∀ᵐ s ∂fairHaar, F (f (physicalInterleaveTape x s)) (f x)

/-- The family is fixed for the entire Borel relation, before either the
homomorphism or the base is supplied. Fibers here are literal point fibers. -/
def Payload1072 : Prop :=
  ∀ {S : Set Cantor}, MeasurableSet S →
    ∀ (F : S → S → Prop), Equivalence F →
      MeasurableSet {p : S × S | F p.1 p.2} → (∀ y, {z | F y z}.Countable) →
      ∃ ψ : ℕ → S → Cantor,
        (∀ j, Measurable (ψ j)) ∧
        (∀ y z, F y z → Set.range (fun i => ψ i y) = Set.range (fun i => ψ i z)) ∧
        ∀ (f : Cantor → S), Measurable f →
          (∀ x y, actualTapeDegreeSame x y → F (f x) (f y)) →
          ∀ (b : Cantor) (G : Set Cantor), MeasurableSet G → fairHaar Gᶜ = 0 →
          (∀ u, {w | w ∈ G ∧ f (physicalInterleaveTape b w) = u}.Countable) →
          ∀ᵐ w ∂fairHaar, ∃ j, ψ j (f (physicalInterleaveTape b w)) = b

end InvariantsUniversality.InvariantChoice.FiniteSlices
