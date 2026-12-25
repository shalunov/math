import IUGregoryActualAttachForcedMarkedType
import IUGregoryActualOriginalMarkedFragmentPhysicalReader

open Set Function

namespace InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead

/-- Positive existential work uses a literal singleton index set
and the actual physically read body at the same N+1 assignment.
No invented dummy type or desired witness is part of this program. -/
theorem actual_single_marked_witness_type
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ} {p : Formula (n+1)}
    (body : ActualMarkedFormulaRead.{0} (E:=E) nums B p)
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ r,ModelsSetPair (rawMem E) r a b)
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (ins : HasInternalInsert (rawMem E)) :
    ∃ (J : ℕ) (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
      (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
        (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) n J T.typeRoots),
      ∃ _selected : {i : ℕ // rawMem E i J},
      ∀ i,∃ q∈Q.Q.types i,∀ (X : Type) (I : RelationTape X) (t : Fin (n+1)→X),
        (theoryRealizes (Q.Q.types i) I t ↔ p.realize I t) ∧ (q.realize I t ↔ p.realize I t) := by
  let R := rawMem E
  obtain ⟨J,hJ⟩ := ins (nums 0) (nums 0)
  let T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J := {
    typeParam := body.root
    q := DeltaFormula.equal 2 1
    typedMarked := by
      intro i _ r y z h
      have e : r=body.root := h
      subst r
      exact ⟨body.typed,body.marked⟩
  }
  obtain ⟨Q⟩ := B.original_tagged_test_in_canonical_marked_fragment.{0} wf parser H tags hn hb hnb pair sep union T
  let i₀ : {i : ℕ // R i J} := ⟨nums 0,(hJ _).mpr (Or.inl rfl)⟩
  refine ⟨J,T,Q,i₀,?_⟩
  intro i
  let q := B.markedSelectedFormula wf nums (n+1) body.root
  have hQ : Q.Q.types i={q} := by
    rw [Q.types_exact]
    ext f
    constructor
    · rintro ⟨r,⟨y,z,h⟩,rfl⟩
      have e : r=body.root := h
      subst r
      rfl
    · intro h
      have e : f=q := h
      exact ⟨body.root,⟨nums 0,nums 0,rfl⟩,e.symm⟩
  refine ⟨q,(hQ.symm ▸ (rfl : q∈({q} : Set (Formula (n+1))))),?_⟩
  intro X I t
  have read := body.selected_same_assignment H wf parser tags hn hb hnb X I t
  refine ⟨?_,read⟩
  rw [hQ]
  exact ⟨fun h=>read.mp (h q rfl),fun h f hf=>(show f=q from hf).symm ▸ read.mpr h⟩

end InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead

#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.actual_single_marked_witness_type
