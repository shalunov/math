import IUGregoryActualCanonicalDirectSetTruth
import IUGregoryActualCanonicalOmegaStandard
import IUGregoryActualDirectParserPhysicalSchema

open Set Function
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

theorem OmegaStandard.literal_syntax_tags {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {ω : ℕ}
    (h : OmegaStandard E nums ω) (hPair : ExactRawPairing (rawMem E)) :
    ∃ unary, DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3) ∧
      rawMem E (nums 1) unary ∧ rawMem E (nums 2) unary ∧ nums 1≠nums 2 := by
  obtain ⟨u,hu⟩ := hPair (nums 1) (nums 2)
  have ne {i j : ℕ} (hij : i≠j) : nums i≠nums j := fun e=>hij (h.nat_injective e)
  refine ⟨u,⟨?_,?_,ne (by decide)⟩,(hu _).mpr (Or.inl rfl),(hu _).mpr (Or.inr rfl),
    ne (by decide)⟩
  · intro hu0
    rcases (hu _).mp hu0 with e|e
    · exact ne (by decide : 0≠1) e
    · exact ne (by decide : 0≠2) e
  · intro hu3
    rcases (hu _).mp hu3 with e|e
    · exact ne (by decide : 3≠1) e
    · exact ne (by decide : 3≠2) e

end InvariantsUniversality.GregoryFragment
