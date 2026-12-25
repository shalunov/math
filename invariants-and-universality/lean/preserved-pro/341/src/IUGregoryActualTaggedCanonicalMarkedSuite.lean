import IUGregoryActualTaggedCutCheckOfFormed
import IUGregoryActualOriginalIndexedTheoryData
import IUGregoryActualTypedTotalWidthTransport
import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryActualOriginalDirectSetCodesSigned
import IUGregoryNativeRawPairAndRunValueStock
import IUGregoryNativeRawCollectionStock
import IUGregoryRawInternalUnionStock
import IUGregorySaturationElementaryUnion

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Endpoints of the actual pair rows in c with first component i.
The raw object of all endpoints is obtained by bounded separation
inside two unions of c, not by external collection or replacement. -/
theorem actual_tagged_cut_roots_in_model {E : ℕ→ℕ→Bool}
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (c i : ℕ) : ∃ g,∀ p,rawMem E p g ↔
      ∃ row,rawMem E row c ∧ ModelsSetPair (rawMem E) row i p := by
  let R := rawMem E
  obtain ⟨a,ha⟩ := union c
  obtain ⟨b,hb⟩ := union a
  let q : DeltaFormula 3 :=
    DeltaFormula.bExists 0 (fun up row=>DeltaFormula.actualPair row (up 1) (up 2))
  have read (p : ℕ) :
      q.realize R (Fin.snoc (![c,i] : Fin 2→ℕ) p) ↔
        ∃ row,R row c ∧ ModelsSetPair R row i p := by
    simp only [q,DeltaFormula.realize_bExists,DeltaFormula.realize_actualPair,
      Fin.snoc_castSucc,Fin.snoc_last] <;> rfl
  obtain ⟨g,hg⟩ := sep 2 q ![c,i] b
  refine ⟨g,fun p=>(hg p).trans ?_⟩
  rw [read p]
  constructor
  · exact And.right
  · rintro ⟨row,hrow,hpair⟩
    obtain ⟨s,t,hs,ht,hr⟩ := hpair
    have tA : R t a := (ha t).mpr ⟨row,hrow,(hr t).mpr (Or.inr rfl)⟩
    have pB : R p b := (hb p).mpr ⟨t,tA,(ht p).mpr (Or.inr rfl)⟩
    exact ⟨pB,row,hrow,s,t,hs,ht,hr⟩

namespace RawBank

/-- The actual represented index/root families used by Gregory's
uniform saturation test, and the actual existential check for each
common raw cut and each admitted index. -/
structure OriginalTaggedTestRead {E : ℕ→ℕ→Bool} (B : RawBank)
    (wf : WellFounded B.Depends) (nums : ℕ→ℕ) (P : SubformulaFragment)
    (n J : ℕ) (types : ℕ→Set ℕ) where
  Q : UniformSaturationTest P n
    {i : ℕ // rawMem E i J} {c : ℕ // RawTaggedTypeCut (rawMem E) J types c}
  types_exact : ∀ i, Q.types i = B.markedSelectedFormula wf nums (n+1) '' types i.val
  slices_exact : ∀ c i, Q.slices c i = B.markedSelectedFormula wf nums (n+1) ''
    {p | ∃ row,rawMem E row c.val ∧ ModelsSetPair (rawMem E) row i.val p}
  exactRead : ∀ (D : Type u) (I : RelationTape D) (t : Fin n→D) c i,
    (Q.check c i).realize I t ↔
      ∃ a,∀ p ∈ Q.slices c i,p.realize I (Fin.snoc t a)
  types_in_fragment : ∀ i,Q.types i ⊆ P.formulas (n+1)

/-- One physical check for a literal common cut. Pull the members
of the i-slice back to their actual raw root set g, then use g as the
actual set-conjunction body and bind one fresh variable. -/
theorem actual_original_tagged_cut_check
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n J : ℕ} (B : RawBank)
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (c : {c : ℕ // RawTaggedTypeCut (rawMem E) J T.typeRoots c})
    (i : {i : ℕ // rawMem E i J}) :
    ∃ check : Formula n,
      check ∈ (originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n ∧
      ∀ (D : Type u) (I : RelationTape D) (t : Fin n→D),check.realize I t ↔
        ∃ a, ∀ p ∈ B.markedSelectedFormula wf nums (n+1) ''
          {j | ∃ row,rawMem E row c.val ∧ ModelsSetPair (rawMem E) row i.val j},
          p.realize I (Fin.snoc t a) := by
  obtain ⟨g,hg⟩ := actual_tagged_cut_roots_in_model sep union c.val i.val
  obtain ⟨m,hm⟩ := pair (nums 3) g
  obtain ⟨k,hk⟩ := pair (nums 2) m
  exact ⟨_,(B.actual_original_tagged_cut_check_of_formed.{u} wf parser H T c i g m k hg hm hk).2.2⟩

/-- The actual finite-cut checks and original indexed type roots form
one exact uniform saturation test. No A-finite cut is replaced by an
arbitrary external finite subfamily, and no check or fragment
membership is assumed. -/
theorem original_tagged_test_in_canonical_marked_fragment
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n J : ℕ} (B : RawBank)
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (_tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (_hn : rawMem E (nums 1) unary) (_hb : rawMem E (nums 2) unary) (_hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J) :
    Nonempty (OriginalTaggedTestRead.{u} (E:=E) B wf nums
      (originalMarkedSubformulaFragment wf parser H.nat_injective) n J T.typeRoots) := by
  let P := originalMarkedSubformulaFragment wf parser H.nat_injective
  let C := {c : ℕ // RawTaggedTypeCut (rawMem E) J T.typeRoots c}
  let X := {i : ℕ // rawMem E i J}
  have ready := fun (c : C) (i : X)=>
    B.actual_original_tagged_cut_check.{u} wf parser H pair sep union T c i
  let Q : UniformSaturationTest P n X C := {
    types i := B.markedSelectedFormula wf nums (n+1) '' T.typeRoots i.val
    slices c i := B.markedSelectedFormula wf nums (n+1) ''
      {p | ∃ row,rawMem E row c.val ∧ ModelsSetPair (rawMem E) row i.val p}
    subbank := by
      intro c i p
      rintro ⟨j,⟨row,hrow,hr⟩,rfl⟩
      obtain ⟨k,j',_,hRoot,hPair⟩ := c.property row hrow
      obtain ⟨e₁,e₂⟩ := hr.components_unique hPair
      subst k
      subst j'
      exact ⟨j,hRoot,rfl⟩
    check c i := Classical.choose (ready c i)
    check_mem c i := (Classical.choose_spec (ready c i)).1 }
  refine ⟨⟨Q,fun _=>rfl,fun _ _=>rfl,?_ ,?_⟩⟩
  · intro D I t c i
    exact (Classical.choose_spec (ready c i)).2 D I t
  · intro i p
    rintro ⟨j,hj,rfl⟩
    obtain ⟨typed,marked⟩ := T.typedMarked_of_mem_typeRoots i.property hj
    exact originalMarkedSubformulaFragment_contains_selected (base:=n+1) (d:=0) wf parser
      H.nat_injective typed marked

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_tagged_cut_roots_in_model
#print axioms InvariantsUniversality.GregoryFragment.RawBank.actual_original_tagged_cut_check
#print axioms InvariantsUniversality.GregoryFragment.RawBank.original_tagged_test_in_canonical_marked_fragment
