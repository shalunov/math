import IUGregoryActualNamedSchedulerBasis
import IUGregoryActualOriginalLiteralSyntaxTags
import IUGregoryNormalizedActualWFPart
import IUGregoryActualGammaNativeOperations
import IUGregoryWFValidDirectParser

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

namespace NormalizedActualWFPart

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (M : NormalizedActualWFPart E nums omega)

noncomputable def parserBank : RawBank := RawBank.actualDirectParser M.bits M.nfNums

/-- Build the actual native input from an ambient omega-model's
accessible part. The native primitive rules are produced by one
real bounded-collection width plan. The raw ambient rank order is
not assumed well founded, and the internal parser is constructed
rather than taken from a well-foundedness oracle. -/
theorem actual_native_environment_exists {A : Type} [LinearOrder A] (rk : ℕ→A)
    (up : ∀ x y,rawMem E x y → rk x<rk y)
    (cofinal : ∀ y a,a<rk y→∃ x,rawMem E x y ∧ a≤rk x)
    (coll : RawCollectsBoundedRankMin rk (rawMem E))
    (ext : ∀ a b,(∀ i,rawMem E i a ↔ rawMem E i b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E)) :
    Nonempty (ActualGammaEnvironment M.bits M.nfNums M.parserBank) := by
  let H := M.standard_normalized
  obtain ⟨u,tags,negTag,binderTag,ne⟩ := H.literal_syntax_tags
    (unordered_pairing_of_actual_ordered_pairs (M.pair pair))
  obtain ⟨F,_omega,hAtom,hId,_u,hNeg,hBinder,hAll⟩ :=
    OmegaStandard.actual_named_scheduler_basis (eqSym:=M.nfNums 0)
      H tags negTag binderTag ne (M.extensional ext) (M.pair pair) (M.collect rk up cofinal coll)
      (M.sep sep) (M.union union)
  have valid : M.parserBank.ValidDirectParser M.bits M.nfNums
      (M.nfNums 0) (M.nfNums 1) (M.nfNums 2) (M.nfNums 3) :=
    RawBank.actualDirectParser_valid H
  exact ⟨⟨F,M.well_founded,hAtom,hId,hNeg,hBinder,hAll,
    RawBank.validDirectParser_depends_wf valid M.well_founded,valid⟩⟩

end NormalizedActualWFPart
end InvariantsUniversality.GregoryFragment
