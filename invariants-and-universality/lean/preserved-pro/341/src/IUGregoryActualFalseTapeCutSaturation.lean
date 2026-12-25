import IUGregoryActualFalseOriginalTapeProfile
import IUGregoryActualCollectIndexedRootCut
import IUGregoryActualCommonSaturationTransport
import IUGregoryActualRawFiniteSyntaxObjects
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

def identityRefutationRunF (falseRead : DeltaFormula 3) : DeltaFormula 4 :=
  (DeltaFormula.equal 1 2).and (falseRead.relabelSlots ![0,1,3])

theorem realize_identityRefutationRunF {D : Type u} (R : D→D→Prop)
    (falseRead : DeltaFormula 3) (param old new cert : D) :
    (identityRefutationRunF falseRead).realize R ![param,old,new,cert] ↔
      old=new ∧ falseRead.realize R ![param,old,cert] := by
  simp only [identityRefutationRunF,DeltaFormula.realize,realize_relabelSlots]
  have e : (![param,old,new,cert] : Fin 4→D) ∘ (![0,1,3] : Fin 3→Fin 4) = ![param,old,cert] := by
    funext i
    fin_cases i <;> rfl
  rw [e]; rfl

end DeltaFormula

namespace ActualOriginalIndexedTheory

/-- The exact falsity certificates for one fixed finite tuple
give one real A-finite tagged cut containing a failure at every
actual index. No semantic selection is performed inside A. -/
theorem collect_one_refuted_root_per_index
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n J : ℕ}
    (T : ActualOriginalIndexedTheory (E:=E) nums B n J)
    (wf : WellFounded B.Depends) (s : Fin n→D)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E))
    (falseRead : DeltaFormula 3) (packet : ℕ)
    (certificate : ∀ i,rawMem E i J→∀ p,p∈T.typeRoots i→(
      (∃ c,falseRead.realize (rawMem E) ![packet,p,c]) ↔
        ¬ (B.markedSelectedFormula wf nums n p).realize (falseOriginalTape D) s))
    (failure : ∀ i,rawMem E i J→∃ p,p∈T.typeRoots i ∧
      ¬ (B.markedSelectedFormula wf nums n p).realize (falseOriginalTape D) s) :
    ∃ cut,RawTaggedTypeCut (rawMem E) J T.typeRoots cut ∧
      ∀ i,rawMem E i J→∃ p row,rawMem E row cut ∧ ModelsSetPair (rawMem E) row i p ∧
        ¬ (B.markedSelectedFormula wf nums n p).realize (falseOriginalTape D) s := by
  let R := rawMem E
  let run := DeltaFormula.identityRefutationRunF falseRead
  obtain ⟨param,hParam⟩ := pair T.typeParam packet
  have typedOut (i p y z out cert : ℕ) (hi : R i J)
      (hQ : T.q.realize R ![i,T.typeParam,p,y,z])
      (hRun : run.realize R ![packet,p,out,cert]) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
        B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4) := by
    have eq := ((DeltaFormula.realize_identityRefutationRunF R falseRead packet p out cert).mp hRun).1
    exact eq ▸ T.typedMarked i hi p y z hQ
  let U := T.movedByActualPacket run param packet hParam typedOut
  have moved (i : ℕ) (hi : R i J) (p : ℕ) :
      p∈U.typeRoots i ↔ p∈T.typeRoots i ∧
        ¬ (B.markedSelectedFormula wf nums n p).realize (falseOriginalTape D) s := by
    rw [T.movedByActualPacket_roots run param packet hParam pair typedOut]
    constructor
    · rintro ⟨old,y,z,c,hQ,hRun⟩
      obtain ⟨rfl,hFalse⟩ := (DeltaFormula.realize_identityRefutationRunF R falseRead packet old p c).mp hRun
      exact ⟨⟨y,z,hQ⟩,(certificate i hi _ ⟨y,z,hQ⟩).mp ⟨c,hFalse⟩⟩
    · rintro ⟨⟨y,z,hQ⟩,hNot⟩
      obtain ⟨c,hFalse⟩ := (certificate i hi p ⟨y,z,hQ⟩).mpr hNot
      exact ⟨p,y,z,c,hQ,(DeltaFormula.realize_identityRefutationRunF R falseRead packet p p c).mpr ⟨rfl,hFalse⟩⟩
  have existsU (i : ℕ) (hi : R i J) : ∃ p,p∈U.typeRoots i := by
    obtain ⟨p,hp,hFalse⟩ := failure i hi
    exact ⟨p,(moved i hi p).mpr ⟨hp,hFalse⟩⟩
  obtain ⟨cut,hCut,hEach⟩ := U.actual_collect_one_root_per_index pair coll sep union existsU
  refine ⟨cut,?_ ,?_⟩
  · intro row hr
    obtain ⟨i,p,hi,hp,hRow⟩ := hCut row hr
    exact ⟨i,p,hi,((moved i hi p).mp hp).1,hRow⟩
  · intro i hi
    obtain ⟨p,row,hr,hp,hRow⟩ := hEach i hi
    exact ⟨p,row,hr,hRow,((moved i hi p).mp hp).2⟩

end ActualOriginalIndexedTheory

/-- The infinite all-relations-false tape satisfies the entire
actual indexed saturation test once failure of a selected formula
at a fixed finite equality assignment has its bounded physical
certificate. One actual common cut refutes all indices and all
n+1 possible last-slot equality profiles at once. The old pure
erasure and any abstract semantic collection are unnecessary. -/
theorem original_false_tape_saturated_from_actual_refutation
    {D : Type} [Infinite D] {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega n J : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (P : SubformulaFragment)
    (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums P n J T.typeRoots)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))
    (falseRead : DeltaFormula 3)
    (codeAssignment : ∀ s : Fin (n+1)→D,∃ packet,∀ i,rawMem E i J→∀ p,p∈T.typeRoots i→(
      (∃ c,falseRead.realize (rawMem E) ![packet,p,c]) ↔
        ¬ (B.markedSelectedFormula wf nums (n+1) p).realize (falseOriginalTape D) s)) :
    check.Q.holds (falseOriginalTape D) := by
  classical
  let R := rawMem E
  intro t localFinite
  by_contra no
  obtain ⟨roster,profiles⟩ := exists_one_slot_profile_roster t
  have fails (r : Fin (n+1)) (i : ℕ) (hi : R i J) : ∃ p,p∈T.typeRoots i ∧
      ¬ (B.markedSelectedFormula wf nums (n+1) p).realize (falseOriginalTape D) (Fin.snoc t (roster r)) := by
    by_contra all
    let i' : {i : ℕ // R i J} := ⟨i,hi⟩
    apply no
    refine ⟨i',roster r,?_⟩
    intro f hf
    rw [check.types_exact i'] at hf
    obtain ⟨p,hp,rfl⟩ := hf
    by_contra bad
    exact all ⟨p,hp,bad⟩
  have aCut (r : Fin (n+1)) :
      ∃ c,RawTaggedTypeCut R J T.typeRoots c ∧
        ∀ i,R i J→∃ p row,R row c ∧ ModelsSetPair R row i p ∧
          ¬ (B.markedSelectedFormula wf nums (n+1) p).realize (falseOriginalTape D) (Fin.snoc t (roster r)) := by
    obtain ⟨packet,h⟩ := codeAssignment (Fin.snoc t (roster r))
    exact T.collect_one_refuted_root_per_index wf (Fin.snoc t (roster r)) pair coll sep union
      falseRead packet h (fails r)
  let cutAt (r : Fin (n+1)) := Classical.choose (aCut r)
  have cutSpec (r : Fin (n+1)) := Classical.choose_spec (aCut r)
  have empty (x : ℕ) : ¬R x (nums 0) := fun h=>Bool.false_ne_true ((H.1 x).symm.trans h)
  obtain ⟨bank,hBank⟩ := actual_finite_member_set R (nums 0) empty ins cutAt
  obtain ⟨whole,hWhole⟩ := union bank
  have actualCut : RawTaggedTypeCut R J T.typeRoots whole := by
    intro row hr
    obtain ⟨cut,hcut,hrow⟩ := (hWhole row).mp hr
    obtain ⟨r,rfl⟩ := (hBank cut).mp hcut
    exact (cutSpec r).1 row hrow
  let c : {v : ℕ // RawTaggedTypeCut R J T.typeRoots v} := ⟨whole,actualCut⟩
  obtain ⟨i,a,hs⟩ := localFinite c
  obtain ⟨r,profile⟩ := profiles a
  obtain ⟨p,row,hRow,hPair,hBad⟩ := (cutSpec r).2 i.val i.property
  have inWhole : R row whole := (hWhole row).mpr
    ⟨cutAt r,(hBank _).mpr ⟨r,rfl⟩,hRow⟩
  have asked : B.markedSelectedFormula wf nums (n+1) p ∈ check.Q.slices c i := by
    rw [check.slices_exact c i]
    exact ⟨p,⟨row,inWhole,hPair⟩,rfl⟩
  exact hBad (((B.markedSelectedFormula wf nums (n+1) p).realize_false_original_tape_profile _ _ profile).mp
    (hs _ asked))

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.original_false_tape_saturated_from_actual_refutation
