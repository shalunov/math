import IUGregoryActualPrintedInjectiveOrderedReads
import IUGregoryPrintedBarePinCompletionBridge

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryPairs
open InvariantsUniversality.GregoryCollapse
open scoped Classical
universe actualPrintedArrowX

def PrintedInjectiveFirstJumpReduction {X : Type actualPrintedArrowX}
    [MeasurableSpace X] (F : Setoid X) : Prop :=
  ∃ g : X→InjectiveFirstJumpList,Measurable g ∧
    ∀ x y,F.r x y↔range (g x).val=range (g y).val

def PrintedFirstJumpInclusionAntichain {X : Type actualPrintedArrowX}
    [MeasurableSpace X] (F : Setoid X) : Prop :=
  ∃ f : X→ValueList,Measurable f ∧ (∀ x y,F.r x y↔range (f x)=range (f y)) ∧
    ∀ x y,range (f x)⊆range (f y)→F.r x y

theorem printedGroundPin_on_actual_range_collapse
    {X : Type actualPrintedArrowX} [MeasurableSpace X] (F : Setoid X)
    (hp : PrintedFirstJumpGroundPinned F) (C : HostBorelCoding X)
    (S : Set Cantor) [Infinite S] :
    HostBooleanPinnedOn C
      (actualPosetROIndependentProduct (CollapseCondition S) (CollapseCondition S)) F.r univ := by
  let p : CollapseCondition S := CollapseCondition.empty
  have h : condition p≠(⊥ : PosetRO (CollapseCondition S)) := by
    intro e
    exact roSet_bot p ((condition_le_iff p _).mp e.le)
  let _ : Nontrivial (PosetRO (CollapseCondition S)) := nontrivial_of_ne _ _ h
  exact hp C _ _ (actualPosetROIndependentProduct (CollapseCondition S) (CollapseCondition S))

/-- The exact printed theorem as a dependency assembly, with its
two genuine Γ producers explicit. All three clauses use the same
original equivalence F and the literal injective host. No source
certification or full theorem is claimed without these inputs. -/
theorem printed_firstJump_equivalences_from_actual_Gamma_outputs
    {X : Type actualPrintedArrowX} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X×X | F.r p.1 p.2})
    (firstΓ : ∀ g : X→InjectiveFirstJumpList,Measurable g →
      (∀ x y,F.r x y↔range (g x).val=range (g y).val) → Nonempty X →
      ∃ C : HostBorelCoding X,∃ Z : FixedOriginalClassifierBank C
        ((Subtype.val : InjectiveFirstJumpList→ValueList) ∘ g),
        FixedComparisonGammaCertificate Z.cH Z.L)
    (secondΓ : FixedHullProperGamma) :
    (BorelHostArrow injectiveFirstJumpSetoid F ↔
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F) ∧
    ((PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F) ↔
      PrintedFirstJumpInclusionAntichain F) := by
  have forward (ha : BorelHostArrow injectiveFirstJumpSetoid F) :
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F := by
    let col (x y : InjectiveFirstJumpList) := firstJumpComparable x.val y.val
    have bcol : MeasurableSet {p : InjectiveFirstJumpList×InjectiveFirstJumpList | col p.1 p.2} :=
      firstJump_comparable_borel.preimage
        ((measurable_subtype_coe.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp measurable_snd))
    obtain ⟨_H,_mH,_hom,g,mg,_into,rg⟩ := ha col bcol (fun _ _=>or_comm)
      (fun x x' y y' e f=>firstJump_comparable_invariant x.val x'.val y.val y'.val e f)
    refine ⟨⟨g,mg,rg⟩,?_⟩
    intro C B Q _ _ _ P
    exact (actual_printedInjective_firstJump_arrow_necessity
      (HostBorelCoding.make ValueList) C F mF ha P).2
  have middle (h : PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F) :
      PrintedFirstJumpInclusionAntichain F := by
    obtain ⟨⟨q,mq,hq⟩,pin⟩ := h
    let g := (Subtype.val : InjectiveFirstJumpList→ValueList) ∘ q
    obtain ⟨a,ma,_analytic,ha,anti⟩ := actual_rawFirstJump_pin_to_antichain_of_fixed_Gamma
      F g (measurable_subtype_coe.comp mq) hq (printedGroundPin_on_actual_range_collapse F pin)
      (firstΓ q mq hq) secondΓ
    exact ⟨a,ma,ha,anti⟩
  have backward (h : PrintedFirstJumpInclusionAntichain F) :
      BorelHostArrow injectiveFirstJumpSetoid F := by
    obtain ⟨a,ma,ha,anti⟩ := h
    exact actual_printedFirstJump_injective_arrow_from_antichain F a ma ha anti
  exact ⟨⟨forward,fun h=>backward (middle h)⟩,⟨middle,fun h=>forward (backward h)⟩⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.printedGroundPin_on_actual_range_collapse
#print axioms InvariantsUniversality.GregoryFragment.printed_firstJump_equivalences_from_actual_Gamma_outputs
