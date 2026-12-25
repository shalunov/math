import IUGregoryActualAdmissibleConsequenceCutReflection
import IUGregoryActualTaggedCommonCutJointCheck
import IUGregoryActualOriginalMarkedFragmentPhysicalReader

open Set Function

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- The represented test is the typed output of the bounded proof
program. The semantic view augments only the ambient types, not the
cuts or their checks, using uniformly equivalent representatives.
Only the actual represented test consumes base saturation. -/
structure ActualConsequenceSaturationView
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank}
    (wf : WellFounded B.Depends) (P : SubformulaFragment) {n m J : ℕ}
    (T : ActualOriginalIndexedTheory (E:=E) nums B (m+1) J)
    (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums P m J T.typeRoots)
    (Γ : Set (Formula n)) (j : Fin (m+1)→Fin (n+1)) {D : Type} (R : RelationTape D) where
  indexed : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J
  checked : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums P n J indexed.typeRoots
  view : UniformSaturationTest P n {i : ℕ // rawMem E i J}
    {c : ℕ // RawTaggedTypeCut (rawMem E) J indexed.typeRoots c}
  slices : view.slices=checked.Q.slices
  holds : view.holds R
  types : ∀ i p,p∈view.types i ↔ p∈P.formulas (n+1) ∧
    BaseConsequence.{0} finitePairBaseReduct
      (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' Q.Q.types i)) p
  reflected : ∀ c,∃ d,∀ i p,p∈view.slices c i →
    BaseConsequence.{0} finitePairBaseReduct
      (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' Q.Q.slices d i)) p

theorem actual_consequence_saturation_view
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m J omega unary : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    {D : Type} (R : RelationTape D) {Γ : Set (Formula n)}
    (A : ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)
    (T : ActualOriginalIndexedTheory (E:=E) nums B (m+1) J)
    (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) m J T.typeRoots)
    (j : Fin (m+1)→Fin (n+1))
    (sat : ∀ (K : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
      (Check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
        (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) n J K.typeRoots),Check.Q.holds R) :
    Nonempty (ActualConsequenceSaturationView wf
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) T Q Γ j R) := by
  let P := RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective
  obtain ⟨G⟩ := ActualConsequenceLayout.actual_exists (A:=A) (T:=T) (j:=j) H pair ins
  let K := G.indexed H rawWF parser ext
  obtain ⟨Check⟩ := B.original_tagged_test_in_canonical_marked_fragment.{0} wf parser H tags hn hb hnb pair sep union K
  let exactTypes (i : {v : ℕ // rawMem E v J}) : Set (Formula (n+1)) :=
    {p | p∈P.formulas (n+1) ∧ BaseConsequence.{0} finitePairBaseReduct
      (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' Q.Q.types i)) p}
  have sound (i : {v : ℕ // rawMem E v J}) (p : Formula (n+1)) (hp : p∈Check.Q.types i) :
      p∈exactTypes i := by
    have mark := Check.types_in_fragment i hp
    rw [Check.types_exact] at hp
    obtain ⟨r,⟨y,z,check⟩,rfl⟩ := hp
    refine ⟨mark,?_⟩
    change BaseConsequence.{0} finitePairBaseReduct
      (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' Q.Q.types i)) _
    rw [Q.types_exact]
    exact (G.actual_packet_forces_full_target H wf rawWF parser tags hn hb hnb ext pair i
      ((G.read_packet H ext i.val r y z).mp check)).2
  let view : UniformSaturationTest P n {i : ℕ // rawMem E i J}
      {c : ℕ // RawTaggedTypeCut (rawMem E) J K.typeRoots c} := {
    types := exactTypes
    slices := Check.Q.slices
    subbank := fun c i p h=>sound i p (Check.Q.subbank c i h)
    check := Check.Q.check
    check_mem := Check.Q.check_mem
  }
  refine ⟨⟨K,Check,view,rfl,?_,fun _ _=>Iff.rfl,?_⟩⟩
  · intro t localCover
    obtain ⟨i,a,hActual⟩ := sat K Check t localCover
    refine ⟨i,a,?_⟩
    intro p hp
    obtain ⟨marked,entails⟩ := hp
    have e : BaseConsequence.{0} finitePairBaseReduct
        (theoryWithFreshType Γ ((fun q=>q.renameSlots j) ''
          ActualConsequenceLayout.literalTarget (T:=T) wf i.val)) p := by
      rwa [Q.types_exact] at entails
    obtain ⟨r,hr,eq⟩ := G.consequence_representative H wf rawWF parser tags hn hb hnb
      ext pair ins coll sep union i marked e
    have hrQ : B.markedSelectedFormula wf nums (n+1) r∈Check.Q.types i := by
      rw [Check.types_exact]
      exact ⟨r,hr,rfl⟩
    exact (eq D R (Fin.snoc t a)).mp (hActual _ hrQ)
  · exact G.actual_common_cut_reflection H wf rawWF parser tags hn hb hnb ext pair coll sep union Q Check

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_consequence_saturation_view
