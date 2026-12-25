import IUGregoryActualOriginalMarkedFragmentPhysicalReader
import IUGregoryActualSemanticFragmentCommitmentHelpers

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace ActualMarkedFormulaRead

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
variable (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))

include tags hn hb hnb pair ins in
theorem actual_semantic_implication_of_read {n : ℕ} {p : Formula n}
    (A : ActualMarkedFormulaRead.{u} (E:=E) nums B p)
    {q : Formula n} (hq : q∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n) :
    UniformSemanticInFragment.{u} (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) (p.gImp q) := by
  obtain ⟨Q⟩ := of_actual_original_member H wf parser tags hn hb hnb pair ins hq
  obtain ⟨imp⟩ := wrapActualImp H parser tags hn hb hnb pair ins A Q
  exact canonical_representative_of_read H wf parser tags hn hb hnb imp

include tags hn hb hnb pair ins in
theorem actual_semantic_all_in_fragment {n : ℕ} {p : Formula (n+1)}
    (hp : p∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas (n+1)) :
    UniformSemanticInFragment.{u} (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) p.allOne := by
  obtain ⟨P⟩ := of_actual_original_member H wf parser tags hn hb hnb pair ins hp
  obtain ⟨all⟩ := wrapActualAll H parser tags hn hb hnb pair P
  exact canonical_representative_of_read H wf parser tags hn hb hnb all

include tags hn hb hnb pair ins in
theorem actual_semantic_false_in_fragment (n : ℕ) :
    UniformSemanticInFragment.{u} (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      (Formula.pureFalse n) := by
  obtain ⟨lastEq⟩ := actual_equality_read H parser tags hn hb hnb pair ins (Fin.last n) (Fin.last n)
  obtain ⟨bad⟩ := wrapActualNeg H parser tags hn hb hnb pair lastEq
  obtain ⟨someBad⟩ := wrapActualExists H parser tags hn hb hnb pair bad
  exact canonical_representative_of_read H wf parser tags hn hb hnb someBad

include tags hn hb hnb pair ins in
theorem actual_semantic_name_imp_in_fragment
    {D : Type u} {n : ℕ} (t : Fin n→D) {q : Formula n}
    (hq : q∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n) :
    UniformSemanticInFragment.{u} (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      ((Formula.nameEqualityDiagram t).gImp q) := by
  obtain ⟨A⟩ := actual_name_equality_diagram_read H parser tags hn hb hnb pair ins t
  exact actual_semantic_implication_of_read H wf parser tags hn hb hnb pair ins A hq

include tags hn hb hnb pair ins in
theorem actual_semantic_both_atom_imps_in_fragment
    {n k l : ℕ} (j : Fin k→Fin n) {q : Formula n}
    (hq : q∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n) :
    UniformSemanticInFragment.{u} (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      ((Formula.relation l j).gImp q) ∧
    UniformSemanticInFragment.{u} (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      ((Formula.relation l j).neg.gImp q) := by
  obtain ⟨A⟩ := actual_relation_read H parser tags hn hb hnb pair ins l j
  obtain ⟨notA⟩ := wrapActualNeg H parser tags hn hb hnb pair A
  exact ⟨actual_semantic_implication_of_read H wf parser tags hn hb hnb pair ins A hq,
    actual_semantic_implication_of_read H wf parser tags hn hb hnb pair ins notA hq⟩

end ActualMarkedFormulaRead
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.actual_semantic_name_imp_in_fragment
