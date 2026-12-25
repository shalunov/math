import IUGregoryActualHostBorelCoding
import IUGregoryActualForcesBorelCore
import IUGregoryActualPairedBooleanNames

universe x y u v

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment
open scoped Classical
variable {B : Type u} {Q : Type v} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q]

def HomogeneousOn {X : Type x} (E col : X→X→Prop) (H : Set X) : Prop :=
  (∀ x∈H,∀ y∈H,¬E x y→¬col x y)∨(∀ x∈H,∀ y∈H,¬E x y→col x y)

def HostBooleanPinnedOn {X : Type x} [MeasurableSpace X] (C : HostBorelCoding X)
    (P : IndependentBooleanProduct B B Q) (E : X→X→Prop) (H : Set X) : Prop :=
  ∀ V : ℕ→ℕ→B,ForcesBorel V (C.code '' H)→
    ForcesBorel (pairedName P V V) {z | E (C.back (evenRead z)) (C.back (oddRead z))}→
    ∃ p∈H,ForcesBorel V {z | E (C.back z) p}
def BorelHostArrow {X : Type x} {Y : Type y}
    [MeasurableSpace X] [MeasurableSpace Y] (E : Setoid X) (F : Setoid Y) : Prop :=
  ∀ col : X→X→Prop,MeasurableSet {p : X×X | col p.1 p.2} →
    (∀ p q,col p q↔col q p) →
    (∀ p p' q q',E.r p p'→E.r q q'→(col p q↔col p' q')) →
    ∃ H : Set X,MeasurableSet H ∧ HomogeneousOn E.r col H ∧
      ∃ f : Y→X,Measurable f ∧ (∀ x,f x∈H) ∧ (∀ p q,F.r p q↔E.r (f p) (f q))

end InvariantsUniversality.HomogeneousHost
