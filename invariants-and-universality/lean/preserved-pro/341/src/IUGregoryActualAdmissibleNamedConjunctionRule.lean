import IUGregoryActualAdmissibleNamedOccurrenceNegation
import IUGregoryActualFormedMarkedOriginalNotAnd

open Function
universe andD

namespace InvariantsUniversality.GregoryFragment

def RawNamedConjunctionOccurrence {D : Type andD} (R : D→D→Prop)
    (omega all parent body args : D) : Prop :=
  ∃ root,ModelsSetPair R parent root args ∧ ModelsSetPair R root all body ∧ RawNamedArgsPacket R omega args

namespace DeltaFormula

/-- Expose the whole literal child roster and the complete old tuple
of the parent conjunction. The evidence contains no new enumeration. -/
def rawNamedConjunctionOccurrenceF {n : ℕ} (omega all parent body args : Fin n) : DeltaFormula n :=
  bindActualPair parent fun up root seen =>
    (DeltaFormula.equal seen (up args)).and
      ((actualPair root (up all) (up body)).and (rawNamedArgsPacketF (up omega) seen))

theorem realize_rawNamedConjunctionOccurrenceF {D : Type andD} (R : D→D→Prop)
    {n : ℕ} (omega all parent body args : Fin n) (v : Fin n→D) :
    (rawNamedConjunctionOccurrenceF omega all parent body args).realize R v ↔
      RawNamedConjunctionOccurrence R (v omega) (v all) (v parent) (v body) (v args) := by
  unfold rawNamedConjunctionOccurrenceF
  have read : (bindActualPair parent (fun up root seen =>
      (DeltaFormula.equal seen (up args)).and
        ((actualPair root (up all) (up body)).and (rawNamedArgsPacketF (up omega) seen)))).realize R v ↔
      ∃ root a,ModelsSetPair R (v parent) root a ∧ a=v args ∧
        ModelsSetPair R root (v all) (v body) ∧ RawNamedArgsPacket R (v omega) a := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro x root y seen
    simp only [DeltaFormula.realize,realize_actualPair,realize_rawNamedArgsPacketF,
      Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨root,a,h,rfl,hp,ha⟩
    exact ⟨root,h,hp,ha⟩
  · rintro ⟨root,h,hp,ha⟩
    exact ⟨root,v args,h,rfl,hp,ha⟩

end DeltaFormula
namespace RawBank

/-- Positive conjunction propagates to every actual selected child
at exactly the old assignment. A failed conjunction supplies one
specific physical child on the same assignment. The proof uses the
true roster, even when its physical members repeat a meaning. -/
theorem rawNamedConjunction_read
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    {D : Type andD} (I : RelationTape D) (names : ℕ→D)
    {parent body args : ℕ}
    (step : RawNamedConjunctionOccurrence (rawMem E) omega (nums 3) parent body args) :
    B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names parent ↔
      ∀ k,rawMem E k body → ∀ packet,ModelsSetPair (rawMem E) packet k args →
        B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names packet := by
  obtain ⟨root,hParent,hAll,width,graph,hArgs,hW,hG⟩ := step
  obtain ⟨n,rfl⟩ := (H.2.2 width).mp hW
  obtain ⟨t,readGraph⟩ := H.rawNamedAssignmentGraph_exact.mp hG
  rw [B.rawNamedOccurrenceValue_of_actual H wf I names t hParent hArgs readGraph,
    B.marked_conjunction_read_at_formed_pair.{andD} wf parser hAll D I (names ∘ t)]
  constructor
  · intro h k hk packet hPacket
    exact (B.rawNamedOccurrenceValue_of_actual H wf I names t hPacket hArgs readGraph).mpr (h k hk)
  · intro h k hk
    obtain ⟨packet,hPacket⟩ := pair k args
    exact (B.rawNamedOccurrenceValue_of_actual H wf I names t hPacket hArgs readGraph).mp (h k hk packet hPacket)

theorem rawNamedConjunction_false_has_actual_named_child
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    {D : Type andD} (I : RelationTape D) (names : ℕ→D)
    {parent body args : ℕ}
    (step : RawNamedConjunctionOccurrence (rawMem E) omega (nums 3) parent body args)
    (h : ¬B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names parent) :
    ∃ k packet,rawMem E k body ∧ ModelsSetPair (rawMem E) packet k args ∧
      ¬B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names packet := by
  classical
  by_contra no
  apply h
  apply (B.rawNamedConjunction_read H wf parser pair I names step).mpr
  intro k hk pkt hp
  by_contra hn
  exact no ⟨k,pkt,hk,hp,hn⟩

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNamedConjunctionOccurrenceF
#print axioms InvariantsUniversality.GregoryFragment.RawBank.rawNamedConjunction_false_has_actual_named_child
