import IUGregoryWFValidDirectParser
import IUGregoryActualOriginalWFFormulaRead
import IUGregoryActualOriginalAddressEqualityTape
import IUGregoryCountableElementaryHulls

open Set Function
open scoped Classical

universe u v
namespace InvariantsUniversality.GregoryFragment

namespace RawBank

/-- On the positive transitive HC witness, every row of the real
parser is well founded. Keep all of these countably many formulas,
so positive agreement is for the original total raw Tarski test,
including unsupported records and their equality padding. -/
noncomputable def allParsedSubformulaFragment (B : RawBank) (wf : WellFounded B.Depends) :
    SubformulaFragment where
  formulas n := range (B.formulaOfWF wf n)
  countable n := Set.countable_range _
  of_neg := by
    intro n p hp
    obtain ⟨i,hi⟩ := hp
    have h : B.Codes i p.neg := hi ▸ B.formulaOfWF_codes wf n i
    cases h with
    | @neg n i j p h child => exact ⟨j,(B.formulaOfWF_codes wf n j).read_unique child⟩
  of_conjunction := by
    intro n ps hp j
    obtain ⟨i,hi⟩ := hp
    have h : B.Codes i (.conjunction ps) := hi ▸ B.formulaOfWF_codes wf n i
    cases h with
    | @conjunction n i ps _ children =>
      exact ⟨B.conjunct n i j,(B.formulaOfWF_codes wf n (B.conjunct n i j)).read_unique (children j)⟩
  of_exists := by
    intro n p hp
    obtain ⟨i,hi⟩ := hp
    have h : B.Codes i p.existsOne := hi ▸ B.formulaOfWF_codes wf n i
    cases h with
    | @existsOne n i j p h child=>exact ⟨j,(B.formulaOfWF_codes wf (n+1) j).read_unique child⟩

end RawBank

/-- The literal reserved equality symbol needs injectivity, and
every ordinary or unsupported raw address transports by its
actual tape read at the same assignment. -/
theorem addressEqualityTape_of_pullback {D : Type u} {X : Type v}
    (nums : ℕ→ℕ) (R : RelationTape D) (f : X↪D) (k l : ℕ) (t : Fin k→X) :
    addressEqualityTape nums (fun m j s=>R m j (f∘s)) k l t ↔
      addressEqualityTape nums R k l (f∘t) := by
  unfold addressEqualityTape
  split
  next h =>
    rcases h.choose with _ | j
    · rcases k with _ | _ | _ | k
      all_goals try rfl
      exact ⟨congrArg f,fun e=>f.injective e⟩
    · rfl
  next => rfl

end InvariantsUniversality.GregoryFragment
