import IUGregoryActualAdmissibleFreshNameSemantics

open Function
universe freshD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- No actual graph row uses the indicated name. This condition is
bounded over the given graph value and the actual components of its
rows. It is stronger than checking the current names in one decoded
provisional carrier. -/
def RawArgsFresh {D : Type freshD} (R : D→D→Prop) (args fresh : D) : Prop :=
  ∃ width graph,ModelsSetPair R args width graph ∧
    ¬∃ row slot,R row graph ∧ ModelsSetPair R row slot fresh

def RawOccurrenceFresh {D : Type freshD} (R : D→D→Prop) (packet fresh : D) : Prop :=
  ∃ form args,ModelsSetPair R packet form args ∧ RawArgsFresh R args fresh

def RawContextFresh {D : Type freshD} (R : D→D→Prop) (ctx fresh : D) : Prop :=
  ∀ row,R row ctx→∃ sign packet,ModelsSetPair R row sign packet ∧ RawOccurrenceFresh R packet fresh

theorem rawOccurrenceAvoidsName_of_fresh
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {p a : ℕ}
    (h : RawOccurrenceFresh (rawMem E) p (nums a)) : RawOccurrenceAvoidsName (E:=E) nums p a := by
  obtain ⟨form,frame,hP,w,graph,hG,free⟩ := h
  intro n root args g t packet argsRead table i e
  obtain ⟨_,eArgs⟩ := hP.components_unique packet
  subst frame
  obtain ⟨_,eGraph⟩ := hG.components_unique argsRead
  subst graph
  obtain ⟨row,hr,hRow⟩ := table.1 i
  exact free ⟨row,nums i.val,hr,e ▸ hRow⟩

theorem rawContextFresh_reassign_same_truth
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (B : RawBank) (wf : WellFounded B.Depends)
    {D : Type freshD} (I : RelationTape D) (name : ℕ→D) (x : D) {ctx a yes no : ℕ}
    (fresh : RawContextFresh (rawMem E) ctx (nums a)) :
    (∀ row,rawMem E row ctx → RawSignedRowHolds (rawMem E) yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I (reassignName name a x)) row) ↔
    (∀ row,rawMem E row ctx → RawSignedRowHolds (rawMem E) yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name) row) := by
  apply forall_congr'
  intro row
  apply imp_congr_right
  intro hr
  refine rawSignedRowHolds_reassign_iff B wf I name x ?_
  intro p hp
  obtain ⟨tag,old,actual,free⟩ := fresh row hr
  exact rawOccurrenceAvoidsName_of_fresh (hp.elim
    (fun pos=>(actual.components_unique pos).2 ▸ free)
    (fun neg=>(actual.components_unique neg).2 ▸ free))

end AdmissibleHenkin
namespace DeltaFormula
open AdmissibleHenkin

def rawArgsFreshF {n : ℕ} (args fresh : Fin n) : DeltaFormula n :=
  bindActualPair args fun up _width graph=>
    (bExists graph fun lift row=>bindActualPair row fun lift' _slot value=>
      .equal value (lift' (lift (up fresh)))).neg

private theorem realize_rawFreshNoValueF {D : Type freshD} (R : D→D→Prop)
    {n : ℕ} (graph fresh : Fin n) (v : Fin n→D) :
    (bExists graph (fun lift row=>bindActualPair row fun up _slot value=>
      .equal value (up (lift fresh)))).realize R v ↔
      ∃ row slot,R row (v graph) ∧ ModelsSetPair R row slot (v fresh) := by
  have rowTest (row : D) :
      (bindActualPair (Fin.last n) (fun up _slot value=>
        .equal value (up (Fin.castSucc fresh)))).realize R (Fin.snoc v row) ↔
      ∃ slot,ModelsSetPair R row slot (v fresh) := by
    let code : DeltaFormula (n+1) := bindActualPair (Fin.last n) fun up _slot value=>
      .equal value (up (Fin.castSucc fresh))
    have read : code.realize R (Fin.snoc v row) ↔
        ∃ slot value,ModelsSetPair R ((Fin.snoc v row : Fin (n+1) → D) (Fin.last n)) slot value ∧ value=v fresh := by
      unfold code
      refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
      intro s slot t value
      simp only [DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last]
    simp only [Fin.snoc_last] at read
    change code.realize R (Fin.snoc v row) ↔ _
    rw [read]
    constructor
    · rintro ⟨slot,value,h,rfl⟩
      exact ⟨slot,h⟩
    · rintro ⟨slot,h⟩
      exact ⟨slot,v fresh,h,rfl⟩
  rw [realize_bExists]
  simp only [rowTest]
  constructor
  · rintro ⟨row,h,slot,edge⟩
    exact ⟨row,slot,h,edge⟩
  · rintro ⟨row,slot,h,edge⟩
    exact ⟨row,h,slot,edge⟩

theorem realize_rawArgsFreshF {D : Type freshD} (R : D→D→Prop)
    {n : ℕ} (args fresh : Fin n) (v : Fin n→D) :
    (rawArgsFreshF args fresh).realize R v ↔ RawArgsFresh R (v args) (v fresh) := by
  unfold rawArgsFreshF RawArgsFresh
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s width t graph
  simp only [DeltaFormula.realize,realize_rawFreshNoValueF,Fin.snoc_castSucc,Fin.snoc_last]

def rawOccurrenceFreshF {n : ℕ} (packet fresh : Fin n) : DeltaFormula n :=
  bindActualPair packet fun up _form args=>rawArgsFreshF args (up fresh)

theorem realize_rawOccurrenceFreshF {D : Type freshD} (R : D→D→Prop)
    {n : ℕ} (packet fresh : Fin n) (v : Fin n→D) :
    (rawOccurrenceFreshF packet fresh).realize R v ↔ RawOccurrenceFresh R (v packet) (v fresh) := by
  unfold rawOccurrenceFreshF RawOccurrenceFresh
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s form t args
  simp only [realize_rawArgsFreshF,Fin.snoc_castSucc,Fin.snoc_last]

def rawContextFreshF {n : ℕ} (ctx fresh : Fin n) : DeltaFormula n :=
  bAll ctx fun up row=>bindActualPair row fun lift _sign packet =>
    rawOccurrenceFreshF packet (lift (up fresh))

theorem realize_rawContextFreshF {D : Type freshD} (R : D→D→Prop)
    {n : ℕ} (ctx fresh : Fin n) (v : Fin n→D) :
    (rawContextFreshF ctx fresh).realize R v ↔ RawContextFresh R (v ctx) (v fresh) := by
  unfold rawContextFreshF RawContextFresh
  rw [realize_bAll]
  apply forall_congr'
  intro row
  apply imp_congr_right
  intro _
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun _ packet => RawOccurrenceFresh R packet (v fresh)) ?_).trans ?_
  · intro s sign t packet
    simp only [realize_rawOccurrenceFreshF,Fin.snoc_castSucc,Fin.snoc_last]
  · rw [Fin.snoc_last]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawContextFresh_reassign_same_truth
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawContextFreshF
