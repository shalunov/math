import IUGregoryActualIndexedLiteralSectionLegal

open Set Function
universe supportD

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

def rawTaggedRootInF {n : ℕ} (used index root : Fin n) : DeltaFormula n :=
  bExists used fun up row=>actualPair row (up index) (up root)

theorem realize_rawTaggedRootInF {D : Type supportD} (R : D→D→Prop)
    {n : ℕ} (used index root : Fin n) (v : Fin n→D) :
    (rawTaggedRootInF used index root).realize R v ↔
      ∃ row,R row (v used) ∧ ModelsSetPair R row (v index) (v root) := by
  simp only [rawTaggedRootInF,realize_bExists,realize_actualPair,Fin.snoc_castSucc,Fin.snoc_last]

/-- Restrict only the target: its program and original witnesses
are untouched. The one extra bounded check reads an actual tagged
(index,root) row from the selected proof-support set. -/
def supportedIndexedTheoryF (q : DeltaFormula 5) : DeltaFormula 5 :=
  bindActualPair 1 fun up param used =>
    (q.relabelSlots ![up 0,param,up 2,up 3,up 4]).and
      (rawTaggedRootInF used (up 0) (up 2))

theorem realize_supportedIndexedTheoryF {D : Type supportD} (R : D→D→Prop)
    (q : DeltaFormula 5) (idx packet root y z param used : D)
    (hPair : ModelsSetPair R packet param used) :
    (supportedIndexedTheoryF q).realize R ![idx,packet,root,y,z] ↔
      q.realize R ![idx,param,root,y,z] ∧
        ∃ row,R row used ∧ ModelsSetPair R row idx root := by
  let v : Fin 5→D := ![idx,packet,root,y,z]
  have read :
      (supportedIndexedTheoryF q).realize R v ↔
      ∃ a c,ModelsSetPair R packet a c ∧ q.realize R ![idx,a,root,y,z] ∧
        ∃ row,R row c ∧ ModelsSetPair R row idx root := by
    unfold supportedIndexedTheoryF
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s a t c
    rw [DeltaFormula.realize,realize_relabelSlots,realize_rawTaggedRootInF]
    have env : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) a) t) c ∘
        (![0,(Fin.last 6).castSucc.castSucc,2,3,4] : Fin 5→Fin 9) = ![idx,a,root,y,z] := by
      funext i
      fin_cases i <;> rfl
    exact and_congr (Iff.of_eq (congrArg (q.realize R) env)) Iff.rfl
  change (supportedIndexedTheoryF q).realize R v ↔ _
  rw [read]
  constructor
  · rintro ⟨a,c,h,ha,hc⟩
    obtain ⟨ea,ec⟩ := h.components_unique hPair
    exact ⟨ea ▸ ha,ec ▸ hc⟩
  · exact fun h=>⟨param,used,hPair,h⟩

end DeltaFormula
namespace ActualOriginalIndexedTheory

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {m J : ℕ}
  (T : ActualOriginalIndexedTheory (E:=E) nums B m J)

def supported {packet used : ℕ} (hPair : ModelsSetPair (rawMem E) packet T.typeParam used) :
    ActualOriginalIndexedTheory (E:=E) nums B m J where
  typeParam := packet
  q := DeltaFormula.supportedIndexedTheoryF T.q
  typedMarked := by
    intro i hi p y z h
    exact T.typedMarked i hi p y z
      ((DeltaFormula.realize_supportedIndexedTheoryF (rawMem E) T.q i packet p y z _ _ hPair).mp h).1

theorem supported_roots {packet used : ℕ}
    (hPair : ModelsSetPair (rawMem E) packet T.typeParam used) (i p : ℕ) :
    p ∈ (T.supported hPair).typeRoots i ↔ p ∈ T.typeRoots i ∧
      ∃ row,rawMem E row used ∧ ModelsSetPair (rawMem E) row i p := by
  constructor
  · rintro ⟨y,z,h⟩
    obtain ⟨orig,hRow⟩ :=
      (DeltaFormula.realize_supportedIndexedTheoryF (rawMem E) T.q i packet p y z _ _ hPair).mp h
    exact ⟨⟨y,z,orig⟩,hRow⟩
  · rintro ⟨⟨y,z,h⟩,hRow⟩
    exact ⟨y,z,(DeltaFormula.realize_supportedIndexedTheoryF (rawMem E) T.q i packet p y z _ _ hPair).mpr
      ⟨h,hRow⟩⟩

end ActualOriginalIndexedTheory
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_supportedIndexedTheoryF
#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalIndexedTheory.supported_roots
