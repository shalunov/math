import IUGregoryActualFullElementarityTheoryLegal
import IUGregoryActualClosedAritySeedLegal
import IUGregoryActualFinitePairGraphAxiomReaders

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- The entire printed typed finite-pair seed, not just its
four graph clauses or its width-subtyping guard, is one actual
one-width A-Sigma-one theory for the canonical marked fragment. -/
theorem actual_native_typed_finite_pair_seed_legal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ i,rawMem E i a ↔ rawMem E i b)→a=b)
    (rawWF : WellFounded (rawMem E)) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B 0
      (typedFiniteExpansionPairTheory (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective))) := by
  let P := RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective
  obtain ⟨elementarity⟩ := actual_native_finitePairElementarityTheory_legal.{u} H ext rawWF wf parser tags hn hb hnb
    pair ins coll sep union
  obtain ⟨graphs⟩ := ActualMarkedFormulaRead.actual_finitePair_graph_seed_legal.{u}
    H parser tags hn hb hnb pair ins
  obtain ⟨ary⟩ := OmegaStandard.actual_finitePairArityTheory_is_legal.{u}
    parser H tags hn hb hnb ext pair ins
  obtain ⟨body⟩ := graphs.union_exists elementarity pair
  have e : ({graphTotalAxiom} ∪ {graphFunctionalAxiom} ∪ {graphInjectiveAxiom} ∪ {graphNonSurjectiveAxiom}) ∪
      finitePairElementarityTheory P = finiteExpansionPairTheory P := by
    ext p
    simp only [Set.mem_union,Set.mem_singleton_iff,finitePairElementarityTheory,finiteExpansionPairTheory,
      Set.mem_setOf_eq]
    tauto
  have K : ActualOriginalAdmittedTheory.{u} (E:=E) nums B 0 (finiteExpansionPairTheory P) := e ▸ body
  exact K.union_exists ary pair

end InvariantsUniversality.GregoryFragment
