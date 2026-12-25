import IUGregoryActualGroundBorelModels
import IUGregoryActualBankAndBooleanValue
import IUGregoryActualPrintedInjectiveNecessity

namespace InvariantsUniversality.GregoryCollapse.CollapseCondition
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open scoped Classical
universe actualInjectiveBorelD
variable {D : Type actualInjectiveBorelD}

/-- The Borel half of the printed code convention likewise needs
ground agreement only on actual injective enumeration codes. An
explicit code of that subtype is true in every actual collapse. -/
theorem actual_collapse_borel_congr_on_injective [Infinite D]
    (g : D→Cantor) (hg : Injective g) (u v : EnumerationTest)
    (same : ∀ q : ValueList,Injective q→ (u.eval q↔v.eval q)) :
    enumerationBooleanValue (groundBitEvent g) u=enumerationBooleanValue (groundBitEvent g) v := by
  obtain ⟨c,hc⟩ := EnumerationTest.exists_code_of_borel firstJump_injectiveLists_borel
  have read (q : ValueList) : c.eval q↔Injective q := (Set.ext_iff.mp hc q).symm
  have eq (q : ValueList) : (bankAnd c u).eval q↔(bankAnd c v).eval q := by
    rw [bankAnd_eval q,bankAnd_eval q]
    exact ⟨fun h=>⟨h.1,(same q ((read q).mp h.1)).mp h.2⟩,
      fun h=>⟨h.1,(same q ((read q).mp h.1)).mpr h.2⟩⟩
  have he := enumerationBoolean_ext (groundBitEvent g) _ _ eq
  rw [bankAnd_booleanValue_exact,bankAnd_booleanValue_exact,
    actualCollapse_original_injective_code_top g hg c read,top_inf_eq,top_inf_eq] at he
  exact he

/-- A reflected Borel hull may be physically clipped to the printed
injective host, without changing its literal Boolean value on any
actual infinite support. No change to its underlying bit predicates. -/
theorem actual_collapse_clip_borel_to_printed_host (b : EnumerationTest) :
    ∃ d : EnumerationTest,
      (∀ q : ValueList,d.eval q↔Injective q ∧ b.eval q) ∧
      ∀ (S : Set Cantor) [Infinite S],
        enumerationBooleanValue (groundBitEvent (Subtype.val : S→Cantor)) d=
          enumerationBooleanValue (groundBitEvent (Subtype.val : S→Cantor)) b := by
  obtain ⟨c,hc⟩ := EnumerationTest.exists_code_of_borel firstJump_injectiveLists_borel
  have read (q : ValueList) : c.eval q↔Injective q := (Set.ext_iff.mp hc q).symm
  refine ⟨bankAnd c b,fun q=>(bankAnd_eval q c b).trans (and_congr (read q) Iff.rfl),?_⟩
  intro S _
  rw [bankAnd_booleanValue_exact,
    actualCollapse_original_injective_code_top (Subtype.val : S→Cantor) Subtype.val_injective c read,
    top_inf_eq]

end InvariantsUniversality.GregoryCollapse.CollapseCondition
#print axioms InvariantsUniversality.GregoryCollapse.CollapseCondition.actual_collapse_borel_congr_on_injective
#print axioms InvariantsUniversality.GregoryCollapse.CollapseCondition.actual_collapse_clip_borel_to_printed_host
