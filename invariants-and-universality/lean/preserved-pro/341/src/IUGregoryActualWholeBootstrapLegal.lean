import IUGregoryActualWholeTypedFinitePairLegal
import IUGregoryActualNativeUpperLegalTransport
import IUGregoryActualNativeShiftFiveLegalTransport
import IUGregoryBootstrapPairReadStock
import IUGregoryActualSemanticReadBank

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Bootstrap Legal is the genuine closed represented theory of a
proper pair plus the one actual lower sentence, then the actual
outer four-predicate interpretation and the outer arity guard.
The original lower's complete fragment theory is not needed. -/
theorem actual_native_typed_bootstrap_legal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ i,rawMem E i a ↔ rawMem E i b)→a=b)
    (rawWF : WellFounded (rawMem E)) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (sigma : Formula 0)
    (legalSigma : ActualOriginalAdmittedTheory.{u} (E:=E) nums B 0 {sigma}) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B 0
      (bootstrapTypedPairTheory (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) sigma)) := by
  let P := RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective
  obtain ⟨pairSeed⟩ := actual_native_typed_finite_pair_seed_legal.{u} H ext rawWF wf parser tags hn hb hnb
    pair ins coll sep union
  obtain ⟨shifted⟩ := legalSigma.native_shift_five_legal H ext rawWF wf parser tags hn hb hnb pair ins coll sep union
  obtain ⟨source⟩ := shifted.union_exists pairSeed pair
  have eq : ((fun p : Formula 0=>p.changeTape (·+5)) '' {sigma}) ∪ typedFiniteExpansionPairTheory P =
      witnessedFinitePairTheory P sigma := by
    simp [witnessedFinitePairTheory]
  let full : ActualOriginalAdmittedTheory.{u} (E:=E) nums B 0 (witnessedFinitePairTheory P sigma) := eq ▸ source
  obtain ⟨outer⟩ := full.native_interpret_finite_tape_legal H ext wf parser tags hn hb hnb pair ins coll sep union
  obtain ⟨guard⟩ := OmegaStandard.actual_finitePairArityTheory_is_legal.{u} parser H tags hn hb hnb ext pair ins
  exact outer.union_exists guard pair

end InvariantsUniversality.GregoryFragment
