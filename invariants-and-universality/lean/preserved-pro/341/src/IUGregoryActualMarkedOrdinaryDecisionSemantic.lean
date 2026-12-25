import IUGregoryActualCanonicalSemanticClosures
import IUGregoryNamedServeStock
import IUGregoryActualFreshTheoryLegalTransport

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Ordinary decisions do not need consequence reflection. If both
signs destroyed acceptability, the original stage would entail the
disjunction of the two failed old-tape tests on the same assignment.
The actual fragment need only have its uniformly valid representative. -/
theorem acceptable_decides_of_uniform_semantic_or
    (P : SubformulaFragment) (red : TapeReduct.{u}) {D : Type u}
    (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n)) (p : Formula n)
    (t : Fin n→D) (h : AcceptableCommitment P red R Γ t)
    (disj : ∀ a∈P.formulas n,∀ b∈P.formulas n,UniformSemanticInFragment.{u} P (a.gOr b)) :
    AcceptableCommitment P red R (insert p Γ) t ∨
      AcceptableCommitment P red R (insert p.neg Γ) t := by
  by_contra failed
  unfold AcceptableCommitment at failed
  push Not at failed
  obtain ⟨⟨a,ha,ca,na⟩,⟨b,hb,cb,nb⟩⟩ := failed
  have both : BaseConsequence red Γ (a.gOr b) := by
    intro X I s hs
    apply (a.realize_gOr (red X I) b s).mpr
    by_cases hp : p.realize I s
    · exact Or.inl (ca X I s (fun q hq=>
        (Set.mem_insert_iff.mp hq).elim (fun e=>e.symm ▸ hp) (hs q)))
    · exact Or.inr (cb X I s (fun q hq=>
        (Set.mem_insert_iff.mp hq).elim (fun e=>e.symm ▸ hp) (hs q)))
  exact ((a.realize_gOr R b t).mp (h.uniform_semantic_test (disj a ha b hb) both)).elim na nb

namespace ActualMarkedFormulaRead

/-- Form the real implication `not a → b` and read it as disjunction.
This avoids requiring the exact external binary connective encoding
to be the chosen enumeration of the physical conjunction. -/
theorem actual_semantic_disjunction_in_fragment
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    {a b : Formula n}
    (ha : a∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n)
    (hB : b∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n) :
    UniformSemanticInFragment.{u} (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      (a.gOr b) := by
  obtain ⟨A⟩ := of_actual_original_member.{u} H wf parser tags hn hb hnb pair ins ha
  obtain ⟨notA⟩ := wrapActualNeg H parser tags hn hb hnb pair A
  obtain ⟨q,hq,read⟩ :=
    actual_semantic_implication_of_read H wf parser tags hn hb hnb pair ins notA hB
  refine ⟨q,hq,fun X I t=>(read X I t).trans ?_⟩
  rw [Formula.realize_gImp,Formula.realize_gOr]
  change (¬a.realize I t → b.realize I t) ↔ (a.realize I t ∨ b.realize I t)
  constructor
  · intro h
    by_cases hA : a.realize I t
    · exact Or.inl hA
    · exact Or.inr (h hA)
  · rintro (hA|hB) hnA
    · exact (hnA hA).elim
    · exact hB

end ActualMarkedFormulaRead
namespace NamedCommitment

/-- Select the ordinary sign on the actual tuple, without mixing the
lower and expanded tape or changing any of its previously named entries. -/
theorem decide_one_at_with_semantic_or
    {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
    {Legal : (n : ℕ)→Set (Formula n)→Prop}
    (A : NamedCommitment P red R Legal) {n : ℕ} (j : Fin n→Fin A.width) (p : Formula n)
    (hOr : ∀ a∈P.formulas A.width,∀ b∈P.formulas A.width,
      UniformSemanticInFragment.{u} P (a.gOr b))
    (hYes : Legal A.width (insert (p.renameSlots j) A.theory))
    (hNo : Legal A.width (insert (p.neg.renameSlots j) A.theory)) :
    ∃ Z : NamedCommitment P red R Legal,Z.Refines A ∧
      (Z.Forces p (A.names ∘ j) ∨ Z.Forces p.neg (A.names ∘ j)) := by
  rcases acceptable_decides_of_uniform_semantic_or P red R A.theory (p.renameSlots j)
      A.names A.acceptable hOr with h|h
  · obtain ⟨Z,hZ,hp⟩ := A.commit_one_at j p h hYes
    exact ⟨Z,hZ,Or.inl hp⟩
  · obtain ⟨Z,hZ,hp⟩ := A.commit_one_at j p.neg h hNo
    exact ⟨Z,hZ,Or.inr hp⟩


/-- Both possible signs are first made *actually Legal*: the old
literal typed root (or its true physical negation) is moved by the
existing bounded same-assignment slot transformation. There is no
whole-carrier change, fresh variable, or open reflection premise
in this ordinary decision. -/
theorem decide_actual_marked_sign_at
    {D : Type} (R : RelationTape D)
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (rawWF : WellFounded (rawMem E))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))
    (A : NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)))
    {n : ℕ} (p : Formula n)
    (hp : p∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n)
    (j : Fin n→Fin A.width) :
    ∃ Z : NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)),
      Z.Refines A ∧ (Z.Forces p (A.names ∘ j) ∨ Z.Forces p.neg (A.names ∘ j)) := by
  obtain ⟨base⟩ := A.legal
  have legal {q : Formula n} (red : ActualMarkedFormulaRead.{0} (E:=E) nums B q) :
      Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B A.width
        (insert (q.renameSlots j) A.theory)) := by
    obtain ⟨atom⟩ := ActualOriginalAdmittedTheory.singleton_exists H pair q red.typed red.marked red.truth
    obtain ⟨moved⟩ := atom.actual_named_rename_legal parser H tags hn hb hnb ext rawWF pair coll sep union ins j
    obtain ⟨joined⟩ := moved.union_exists base pair
    simpa using (show Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B A.width
      (((fun t : Formula n=>t.renameSlots j) '' {q}) ∪ A.theory)) from ⟨joined⟩)
  obtain ⟨read⟩ := ActualMarkedFormulaRead.of_actual_original_member.{0}
    H wf parser tags hn hb hnb pair ins hp
  obtain ⟨neg⟩ := ActualMarkedFormulaRead.wrapActualNeg H parser tags hn hb hnb pair read
  exact A.decide_one_at_with_semantic_or j p
    (fun _ ha _ hB=>ActualMarkedFormulaRead.actual_semantic_disjunction_in_fragment
      H wf parser tags hn hb hnb pair ins ha hB) (legal read) (legal neg)

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.actual_semantic_disjunction_in_fragment
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.decide_one_at_with_semantic_or
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.decide_actual_marked_sign_at
