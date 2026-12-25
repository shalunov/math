import HostLayerPin
import IUGregoryActualBorelHostPinPull
import IUGregoryPrintedBarePinCompletionBridge

namespace InvariantsUniversality.HomogeneousHost

open Set MeasureTheory
open InvariantsUniversality.GregoryFragment

universe x y u v

variable {X : Type x} {Y : Type y} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y]

/-- Pull the pin for the homogeneous restriction back through the reduction
provided by the arrow. The coding of the target already supplies a target
point, hence a host point. This works without a nonemptiness hypothesis. -/
theorem host_arrow_necessity_all
    (E : Setoid X) (F : Setoid Y)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    (mF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (pin : ∃ col : X → X → Prop, MeasurableSet {p : X × X | col p.1 p.2} ∧
      (∀ p q, col p q ↔ col q p) ∧
      (∀ p p' q q', E.r p p' → E.r q q' → (col p q ↔ col p' q')) ∧
      ∀ H : Set X, MeasurableSet H → HomogeneousOn E.r col H →
        ∀ (C : HostBorelCoding X) (B : Type u) (Q : Type v)
          [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q] [Nontrivial B]
          (P : IndependentBooleanProduct B B Q), HostBooleanPinnedOn C P E.r H)
    (arrow : BorelHostArrow E F)
    {B : Type u} {Q : Type v} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q]
    [Nontrivial B] (D : HostBorelCoding Y) (P : IndependentBooleanProduct B B Q) :
    HostBooleanPinnedOn D P F.r univ := by
  obtain ⟨col,mc,sym,inv,pinned⟩ := pin
  obtain ⟨H,mH,hom,f,mf,into,red⟩ := arrow col mc sym inv
  let : Nonempty X := ⟨f (D.back (fun _ _ => false))⟩
  let C := HostBorelCoding.make X
  exact (pinned H mH hom C B Q P).pull_reduction C D P E F mE mF mH f mf into red

/-- Necessity in the changing-host corollary, using the same pinning
predicate as the first-jump equivalences. -/
theorem host_arrow_necessity
    (E : Setoid X) (F : Setoid Y)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
    (mF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (pin : ∃ col : X → X → Prop, MeasurableSet {p : X × X | col p.1 p.2} ∧
      (∀ p q, col p q ↔ col q p) ∧
      (∀ p p' q q', E.r p p' → E.r q q' → (col p q ↔ col p' q')) ∧
      ∀ H : Set X, MeasurableSet H → HomogeneousOn E.r col H →
        ∀ (C : HostBorelCoding X) (B Q : Type)
          [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q] [Nontrivial B]
          (P : IndependentBooleanProduct B B Q), HostBooleanPinnedOn C P E.r H)
    (arrow : BorelHostArrow E F) : PrintedFirstJumpGroundPinned F := by
  intro D B Q _ _ _ P
  exact host_arrow_necessity_all E F mE mF pin arrow D P

end InvariantsUniversality.HomogeneousHost

#print axioms InvariantsUniversality.HomogeneousHost.host_arrow_necessity_all
#print axioms InvariantsUniversality.HomogeneousHost.host_arrow_necessity
