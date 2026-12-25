import IUGregoryActualAdmissiblePointedTargetLeaf

open Set Function
universe supportD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- Every returned target packet is an actual admitted (index,root)
pair recorded by the actual proof envelope. In particular, support
is not a separately supplied external finite subset. -/
def RawProofTargetSupport {D : Type supportD} (R : D→D→Prop)
    (Q : D→D→D→Prop) (no args index envelope used : D) : Prop :=
  ∀ row,R row used→∃ p,ModelsSetPair R row index p ∧
    ∃ node,R node envelope ∧ ∃ j e c,RawProofNode R node j e c ∧
      RawTargetLeafReads R Q no args e p

end AdmissibleHenkin
namespace DeltaFormula
open AdmissibleHenkin

def rawTargetLeafPayloadF {n : ℕ} (q : DeltaFormula 5)
    (param width no args payload root : Fin n) : DeltaFormula n :=
  bindActualPair payload fun up evidence _ =>
    rawTargetLeafReadsF q (up param) (up width) (up no) (up args) evidence (up root)

theorem realize_rawTargetLeafPayloadF {D : Type supportD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width no args payload root : Fin n) (v : Fin n→D) :
    (rawTargetLeafPayloadF q param width no args payload root).realize R v ↔
      ∃ e c,ModelsSetPair R (v payload) e c ∧
        RawTargetLeafReads R (fun p y z=>q.realize R ![v param,v width,p,y,z])
          (v no) (v args) e (v root) := by
  unfold rawTargetLeafPayloadF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s e t c
  simp only [realize_rawTargetLeafReadsF,Fin.snoc_castSucc,Fin.snoc_last]

def rawTargetLeafNodeF {n : ℕ} (q : DeltaFormula 5)
    (param width no args node root : Fin n) : DeltaFormula n :=
  bindActualPair node fun up _ payload =>
    rawTargetLeafPayloadF q (up param) (up width) (up no) (up args) payload (up root)

theorem realize_rawTargetLeafNodeF {D : Type supportD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width no args node root : Fin n) (v : Fin n→D) :
    (rawTargetLeafNodeF q param width no args node root).realize R v ↔
      ∃ j e c,RawProofNode R (v node) j e c ∧
        RawTargetLeafReads R (fun p y z=>q.realize R ![v param,v width,p,y,z])
          (v no) (v args) e (v root) := by
  unfold rawTargetLeafNodeF
  have read :
      (bindActualPair node fun up _ payload =>
        rawTargetLeafPayloadF q (up param) (up width) (up no) (up args) payload (up root)).realize R v ↔
      ∃ j d,ModelsSetPair R (v node) j d ∧ ∃ e c,ModelsSetPair R d e c ∧
        RawTargetLeafReads R (fun p y z=>q.realize R ![v param,v width,p,y,z])
          (v no) (v args) e (v root) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s j t d
    simp only [realize_rawTargetLeafPayloadF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨j,d,h,e,c,hd,hr⟩
    exact ⟨j,e,c,⟨d,h,hd⟩,hr⟩
  · rintro ⟨j,e,c,⟨d,h,hd⟩,hr⟩
    exact ⟨j,d,h,e,c,hd,hr⟩

def rawTargetLeafEnvelopeF {n : ℕ} (q : DeltaFormula 5)
    (param width no args envelope root : Fin n) : DeltaFormula n :=
  bExists envelope fun up node=>rawTargetLeafNodeF q (up param) (up width) (up no) (up args) node (up root)

theorem realize_rawTargetLeafEnvelopeF {D : Type supportD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width no args envelope root : Fin n) (v : Fin n→D) :
    (rawTargetLeafEnvelopeF q param width no args envelope root).realize R v ↔
      ∃ node,R node (v envelope) ∧ ∃ j e c,RawProofNode R node j e c ∧
        RawTargetLeafReads R (fun p y z=>q.realize R ![v param,v width,p,y,z])
          (v no) (v args) e (v root) := by
  simp only [rawTargetLeafEnvelopeF,realize_bExists,realize_rawTargetLeafNodeF,
    Fin.snoc_castSucc,Fin.snoc_last]

def rawProofTargetSupportRowF {n : ℕ} (q : DeltaFormula 5)
    (param width no args index envelope row : Fin n) : DeltaFormula n :=
  bindActualPair row fun up actual root =>
    (DeltaFormula.equal actual (up index)).and
      (rawTargetLeafEnvelopeF q (up param) (up width) (up no) (up args) (up envelope) root)

theorem realize_rawProofTargetSupportRowF {D : Type supportD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width no args index envelope row : Fin n) (v : Fin n→D) :
    (rawProofTargetSupportRowF q param width no args index envelope row).realize R v ↔
      ∃ p,ModelsSetPair R (v row) (v index) p ∧
        ∃ node,R node (v envelope) ∧ ∃ j e c,RawProofNode R node j e c ∧
          RawTargetLeafReads R (fun r y z=>q.realize R ![v param,v width,r,y,z])
            (v no) (v args) e p := by
  unfold rawProofTargetSupportRowF
  have read :
      (bindActualPair row fun up actual root =>
        (DeltaFormula.equal actual (up index)).and
          (rawTargetLeafEnvelopeF q (up param) (up width) (up no) (up args) (up envelope) root)).realize R v ↔
      ∃ i p,ModelsSetPair R (v row) i p ∧ i=v index ∧
        ∃ node,R node (v envelope) ∧ ∃ j e c,RawProofNode R node j e c ∧
          RawTargetLeafReads R (fun r y z=>q.realize R ![v param,v width,r,y,z])
            (v no) (v args) e p := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s i t p
    simp only [DeltaFormula.realize,realize_rawTargetLeafEnvelopeF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨i,p,h,rfl,hr⟩
    exact ⟨p,h,hr⟩
  · rintro ⟨p,h,hr⟩
    exact ⟨v index,p,h,rfl,hr⟩

def rawProofTargetSupportF {n : ℕ} (q : DeltaFormula 5)
    (param width no args index envelope used : Fin n) : DeltaFormula n :=
  bAll used fun up row =>
    rawProofTargetSupportRowF q (up param) (up width) (up no) (up args) (up index) (up envelope) row

theorem realize_rawProofTargetSupportF {D : Type supportD} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 5) (param width no args index envelope used : Fin n) (v : Fin n→D) :
    (rawProofTargetSupportF q param width no args index envelope used).realize R v ↔
      RawProofTargetSupport R (fun r y z=>q.realize R ![v param,v width,r,y,z])
        (v no) (v args) (v index) (v envelope) (v used) := by
  simp only [rawProofTargetSupportF,realize_bAll,realize_rawProofTargetSupportRowF,
    Fin.snoc_castSucc,Fin.snoc_last,RawProofTargetSupport]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawProofTargetSupportF
