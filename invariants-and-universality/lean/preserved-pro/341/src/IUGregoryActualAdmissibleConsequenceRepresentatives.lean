import IUGregoryActualAdmissibleConsequenceSound
import IUGregoryActualTaggedCanonicalMarkedSuite
import IUGregoryActualOriginalMarkedFragmentPhysicalReader

open Set Function
universe reprD

namespace InvariantsUniversality.GregoryFragment
namespace ActualMarkedFormulaRead

/-- A logical support formula and its actual physical realization
may have different syntax. What is used by the fair scheduler
is exact equality of truth at the same tuple on *every* carrier,
not membership in a broader fragment or an approximate read. -/
theorem selected_same_assignment
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ}
    {p : Formula n} (A : ActualMarkedFormulaRead.{reprD} (E:=E) nums B p)
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (D : Type reprD) (I : RelationTape D) (t : Fin n→D) :
    (B.markedSelectedFormula wf nums n A.root).realize I t ↔ p.realize I t := by
  let raw := addressEqualityTape nums I
  have eq (u : Fin 2→D) : raw 2 (nums 0) u ↔ u 0=u 1 :=
    addressEqualityTape_at nums H.nat_injective I 0 u
  have original : originalAddressTape nums raw=I := by
    funext k l v
    exact propext (addressEqualityTape_at nums H.nat_injective I (l+1) v)
  have canonical := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb A.typed A.marked raw eq t
  have supplied := A.truth D raw eq t
  change _ ↔ p.realize (originalAddressTape nums raw) t at supplied
  rw [original] at canonical supplied
  exact canonical.symm.trans supplied

end ActualMarkedFormulaRead
namespace AdmissibleHenkin.ActualConsequenceLayout

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m J omega unary : ℕ}
variable {Γ : Set (Formula n)} {A : ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ}
variable {T : ActualOriginalIndexedTheory (E:=E) nums B m J} {j : Fin m→Fin (n+1)}
variable (G : ActualConsequenceLayout (omega:=omega) A T j)

def indexed (H : OmegaStandard E nums omega) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b) :
    ActualOriginalIndexedTheory (E:=E) nums B (n+1) J where
  typeParam := G.param
  q := DeltaFormula.actualConsequenceIndexF A.q T.q
  typedMarked := by
    intro i _ p y z h
    obtain ⟨_,_,_,_,_,v,_,_,hTyped,_⟩ := (G.read_packet H ext i p y z).mp h
    exact H.actual_typed_marked_witness_sound ext parser rawWF
      (show DeltaFormula.actualTypedMarkedWitnessF.realize (rawMem E) ![omega,nums (n+1),p,v 0] from hTyped)

/-- Every exact marked formula consequence has a uniformly identical
physical representative in the bounded consequence roster. The
underlying represented test is the actual raw q; no external
saturation premise is added on the enlarged semantic family. -/
theorem consequence_representative
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (i : {a : ℕ // rawMem E a J}) {p : Formula (n+1)}
    (hp : p∈(RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas (n+1))
    (consequence : BaseConsequence finitePairBaseReduct
      (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' literalTarget (T:=T) wf i.val)) p) :
    ∃ r,r ∈ (G.indexed H rawWF parser ext).typeRoots i.val ∧
      ∀ (D : Type) (I : RelationTape D) (t : Fin (n+1)→D),
        (B.markedSelectedFormula wf nums (n+1) r).realize I t ↔ p.realize I t := by
  obtain ⟨read⟩ := ActualMarkedFormulaRead.of_actual_original_member.{0}
    H wf parser tags hn hb hnb pair ins hp
  have eq := read.selected_same_assignment H wf parser tags hn hb hnb
  have hCons : BaseConsequence.{0} finitePairBaseReduct
      (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' literalTarget (T:=T) wf i.val))
      (B.markedSelectedFormula wf nums (n+1) read.root) :=
    fun D I t h=>(eq D (finitePairBaseReduct D I) t).mpr (transfer_positive_consequence consequence D I t h)
  obtain ⟨z,packet⟩ := G.actual_packet_of_pointwise_consequence H wf rawWF parser tags hn hb hnb ext
    pair ins coll sep union i read.typed read.marked hCons
  exact ⟨read.root,⟨nums 0,z,(G.read_packet H ext i.val read.root (nums 0) z).mpr packet⟩,eq⟩

end AdmissibleHenkin.ActualConsequenceLayout
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualConsequenceLayout.consequence_representative
