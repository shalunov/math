import RCBase
import IU1073Cone
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsAndUniversality.MeasureGeometry

structure Cover (φ : ℕ → Branch) : Prop where
  exactGraph : ∀ a b, actualTapeDegreeSame a b ↔
    ∃ n, a ∈ (φ n).e.source ∧ (φ n).e a = b
  identity : ∃ n, (φ n).e.source = univ ∧ ∀ a, (φ n).e a = a

def degreeSameBoolean (a b : TapeName) : RO :=
  pairEv a b {t | actualTapeDegreeSame t.1 t.2}

def joinName (p : Cantor) (z : TapeName) : TapeName :=
  applyName (physicalInterleaveTape p) z

/-- An order isomorphism of complete Boolean algebras determines every
Boolean operation, including arbitrary suprema and infima. -/
def RandomAlgebra (S : Set RO) : Prop :=
  ClosedBA S ∧ Nonempty (↥S ≃o EventMeasureAlgebra fairHaar)

def Printed : Prop :=
  ∀ (f : Cantor → Cantor), Measurable f →
    (∀ a b, actualTapeDegreeSame a b → actualTapeDegreeSame (f a) (f b)) →
    ∀ (ρ : Measure Cantor), IsProbabilityMeasure ρ →
    ∀ (φ : ℕ → Branch), Cover φ →
    let i := ∀ N : Set Cantor, MeasurableSet N →
      (∀ a b, actualTapeDegreeSame a b → (a ∈ N ↔ b ∈ N)) → ρ N = 0 →
      ∃ s : Cantor, ∀ c, physicalTapeReducesTo s c → f c ∉ N
    let ii := randomBoolean (xi ρ φ) (y f) = ⊤
    let iii := (⨆ z : TapeName, degreeSameBoolean (y f) z ⊓ randomBoolean ρ z) = ⊤
    (i ↔ ii) ∧ (ii ↔ iii) ∧
    (NullSingletonClass ρ → ii → RandomAlgebra (generatedY f)) ∧
    ((Atomless (generatedY f) ∧ RandomAlgebra (generatedY f)) ↔
      ∃ p : Cantor, (⨆ z : TapeName,
        degreeSameBoolean (joinName p (y f)) (joinName p z) ⊓
          randomBoolean fairHaar z) = ⊤)

#print Printed
end InvariantsUniversality.RandomCollapse10B1
