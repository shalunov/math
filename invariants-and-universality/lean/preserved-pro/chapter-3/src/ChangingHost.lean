import HostUp
import HostNecessity
import HostScott
import HostRoster

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryPairs
open Scott

universe x y r w u v

variable {X : Type x} {Y : Type y} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y]

/-- Corollary 3.4.4, last assertion. The relation, classifier and Borelness
    determine the layers before a homogeneous restriction or name is given. -/
theorem ar_host_coloring (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) (cls : Classifiable E) :
    ∃ col : X → X → Prop, MeasurableSet {p : X × X | col p.1 p.2} ∧
      (∀ p q, col p q ↔ col q p) ∧
      (∀ p p' q q', E.r p p' → E.r q q' → (col p q ↔ col p' q')) ∧
      ∀ H : Set X, MeasurableSet H → HomogeneousOn E.r col H →
        ∀ (C : HostBorelCoding X) (B : Type u) (Q : Type v)
          [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q] [Nontrivial B]
          (P : IndependentBooleanProduct B B Q), HostBooleanPinnedOn C P E.r H := by
  obtain ⟨M,m,c⟩ := cls
  obtain ⟨κ,count,wf,eq⟩ := layers E mE m c
  exact host_layer_pin E (leLayer (I:=WithTop κ) M) (layer_borel m) (layer_trans M)
    eq (layer_read m)

/-- The same obstruction expressed on the subtype itself, testing the
    canonical products of ordinary forcing preorders. -/
theorem ar_host_restrictions (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) (cls : Classifiable E) :
    ∃ col : X → X → Prop, MeasurableSet {p : X × X | col p.1 p.2} ∧
      (∀ p q, col p q ↔ col q p) ∧
      (∀ p p' q q', E.r p p' → E.r q q' → (col p q ↔ col p' q')) ∧
      ∀ H : Set X, MeasurableSet H → HomogeneousOn E.r col H →
        PrintedFirstJumpLiteralPosetPinned (Setoid.comap (Subtype.val : H → X) E) := by
  obtain ⟨col,mc,sym,inv,pin⟩ := ar_host_coloring.{x,0,0} E mE cls
  refine ⟨col,mc,sym,inv,fun H mH hom => printedFirstJumpBareGroundPinned_iff_literalPoset.mp ?_⟩
  intro D B Q _ _ _ P
  let : Nonempty X := ⟨(D.back (fun _ _ => false)).val⟩
  let C := HostBorelCoding.make X
  let F := Setoid.comap (Subtype.val : H → X) E
  have mF : MeasurableSet {p : H × H | F.r p.1 p.2} :=
    mE.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))
  exact (pin H mH hom C B Q P).pull_reduction C D P E F mE mF mH Subtype.val
    measurable_subtype_coe (fun y => y.property) (fun _ _ => Iff.rfl)

/-- The unrestricted obstruction in 3.5.3, with the original coding
    and independent Boolean product. -/
theorem classifiable_arrow_pins (E : Setoid X) (F : Setoid Y)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) (cls : Classifiable E)
    (mF : MeasurableSet {p : Y × Y | F.r p.1 p.2}) (arrow : BorelHostArrow E F)
    {B : Type u} {Q : Type v} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q]
    [Nontrivial B] (D : HostBorelCoding Y) (P : IndependentBooleanProduct B B Q) :
    HostBooleanPinnedOn D P F.r univ :=
  host_arrow_necessity_all E F mE mF (ar_host_coloring E mE cls) arrow D P

theorem no_classifiable_host (E : Setoid X) (F : Setoid Y)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) (cls : Classifiable E)
    (mF : MeasurableSet {p : Y × Y | F.r p.1 p.2}) (bad : ¬ PrintedFirstJumpGroundPinned F) :
    ¬ BorelHostArrow E F :=
  fun h => bad (host_arrow_necessity E F mE mF (ar_host_coloring E mE cls) h)

variable [StandardBorelSpace Y] (E : Setoid X) (F : Setoid Y)
    (mE : MeasurableSet {p : X × X | E.r p.1 p.2}) (cls : Classifiable E)
    (above : ∃ j : InjectiveFirstJumpList → X, Measurable j ∧
      ∀ a b, injectiveFirstJumpSetoid.r a b ↔ E.r (j a) (j b))
    (mF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (below : PrintedInjectiveFirstJumpReduction F)

include mE cls above mF below

/-- Corollary 3.4.4, changing the host. -/
theorem ar_host : BorelHostArrow E F ↔ PrintedFirstJumpGroundPinned F := by
  refine ⟨host_arrow_necessity E F mE mF (ar_host_coloring E mE cls), fun pin => ?_⟩
  obtain ⟨j,mj,hj⟩ := above
  exact host_up_arrow E F mE mF below pin j mj hj

theorem ar_host_ordinary : BorelHostArrow E F ↔ PrintedFirstJumpLiteralPosetPinned F :=
  (ar_host E F mE cls above mF below).trans printedFirstJumpBareGroundPinned_iff_literalPoset

/-- Corollary 3.4.4, simultaneous ordered maps with standard Borel targets. -/
theorem ar_host_ordered :
    OrderedHostArrow.{x,y,r,w} E F ↔ PrintedFirstJumpGroundPinned F := by
  refine ⟨fun h => (ar_host E F mE cls above mF below).mp
    (orderedHostArrow_to_arrow E F h), fun pin => ?_⟩
  obtain ⟨j,mj,hj⟩ := above
  exact host_up_ordered E F mE mF below pin j mj hj

#print axioms ar_host_coloring
#print axioms ar_host_restrictions
#print axioms classifiable_arrow_pins
#print axioms no_classifiable_host
#print axioms ar_host
#print axioms ar_host_ordinary
#print axioms ar_host_ordered

end InvariantsUniversality.HomogeneousHost
