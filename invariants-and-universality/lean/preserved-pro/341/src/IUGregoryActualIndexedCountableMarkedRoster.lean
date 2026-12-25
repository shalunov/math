import IUGregoryActualTaggedCanonicalMarkedSuite
import IUGregoryCountableDeltaFormulaRosterOnly
import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Countable.Basic

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
/-- Countable descriptors for all literally represented indexed type
tests. The unbounded external family (i ↦ Set Formula) is recovered,
never put into a missing countability premise. -/
def ActualMarkedTestDescriptor {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ) (B : RawBank) :=
  { d : ℕ × ℕ × ℕ × DeltaFormula 5 //
    ∀ i, rawMem E i d.2.1 → ∀ src y z,
      d.2.2.2.realize (rawMem E) ![i,d.2.2.1,src,y,z] →
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (d.1+1) 0 src ∧
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (d.1+1) (src+4) }

namespace ActualMarkedTestDescriptor

instance countable {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ) (B : RawBank) :
    Countable (ActualMarkedTestDescriptor (E:=E) nums B) := by
  unfold ActualMarkedTestDescriptor
  infer_instance

def indexed {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank}
    (d : ActualMarkedTestDescriptor (E:=E) nums B) :
    ActualOriginalIndexedTheory (E:=E) nums B (d.val.1+1) d.val.2.1 :=
  ⟨d.val.2.2.1,d.val.2.2.2,d.property⟩

noncomputable def selectTest {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {ω unary : ℕ} {B : RawBank}
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums ω) (T : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b, ∃ p, ModelsSetPair (rawMem E) p a b)
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (d : ActualMarkedTestDescriptor (E:=E) nums B) :
    RawBank.OriginalTaggedTestRead.{u} (E:=E) B wf nums
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) d.val.1 d.val.2.1
      d.indexed.typeRoots :=
  Classical.choice (B.original_tagged_test_in_canonical_marked_fragment wf parser H T hn hb hnb
    pair sep union d.indexed)

end ActualMarkedTestDescriptor
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.rosterCode_injective
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedTestDescriptor.selectTest
