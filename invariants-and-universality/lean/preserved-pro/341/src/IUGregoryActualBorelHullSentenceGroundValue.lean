import IUGregoryActualGroundBorelModels
import IUGregoryBorelHullSentenceStock

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open scoped Classical

/-- The literal finite-condition Borel sentence uses exactly the
whole actual infinite carrier and the original unary bit tape,
not a set-code that existentially replaces the model. -/
theorem actual_borelHullSentence_exact_ground_value (b : EnumerationTest)
    (S : Set Cantor) [Infinite S] :
    RawSatisfies (bitTape (Subtype.val : S→Cantor)) (borelHullSentence b) ↔
      enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤ := by
  have h := borelHullSentence_exact (bitTape (Subtype.val : S→Cantor)) b
  rw [unaryTapeRead_bitTape] at h
  have lit := CollapseCondition.literalBorelForcesTop_iff_actualEmpty (Subtype.val : S→Cantor) b
  exact h.trans ⟨fun a=>lit.mpr a.2.2,fun top=>⟨inferInstance,Subtype.val_injective,lit.mp top⟩⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_borelHullSentence_exact_ground_value
