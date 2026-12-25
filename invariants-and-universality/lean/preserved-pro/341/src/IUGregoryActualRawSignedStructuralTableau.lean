import IUGregoryActualRawAdmissibleProofTreeBounded

open Function
universe proofD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- The row holds exactly when the named underlying occurrence has
the indicated sign. Its underlying occurrence includes the complete
finite assignment; the two opposite signs always use the same packet. -/
def RawSignedRowHolds {D : Type proofD} (R : D→D→Prop)
    (yes no : D) (value : D→Prop) (row : D) : Prop :=
  (∃ x,ModelsSetPair R row yes x ∧ value x) ∨
    ∃ x,ModelsSetPair R row no x ∧ ¬value x

theorem rawSignedRowHolds_yes {D : Type proofD} {R : D→D→Prop}
    {yes no row x : D} {value : D→Prop} (hSign : yes≠no)
    (hRow : ModelsSetPair R row yes x) : RawSignedRowHolds R yes no value row ↔ value x := by
  constructor
  · rintro (⟨y,hy,hv⟩|⟨y,hy,_⟩)
    · exact (hy.components_unique hRow).2 ▸ hv
    · exact False.elim (hSign (hRow.components_unique hy).1)
  · intro h
    exact Or.inl ⟨x,hRow,h⟩

theorem rawSignedRowHolds_no {D : Type proofD} {R : D→D→Prop}
    {yes no row x : D} {value : D→Prop} (hSign : yes≠no)
    (hRow : ModelsSetPair R row no x) :
    RawSignedRowHolds R yes no value row ↔ ¬value x := by
  constructor
  · rintro (⟨y,hy,_⟩|⟨y,hy,hv⟩)
    · exact False.elim (hSign (hy.components_unique hRow).1)
    · exact (hy.components_unique hRow).2 ▸ hv
  · intro h
    exact Or.inr ⟨x,hRow,h⟩

def RawSignedContextClash {D : Type proofD} (R : D→D→Prop)
    (yes no ctx : D) : Prop :=
  ∃ zr nr x,R zr ctx ∧ R nr ctx ∧ ModelsSetPair R zr yes x ∧ ModelsSetPair R nr no x

def RawSignedContextCloses {D : Type proofD} (R : D→D→Prop)
    (yes no : D) (value : D→Prop) (ctx : D) : Prop :=
  ¬∀ row,R row ctx→RawSignedRowHolds R yes no value row

theorem rawSignedContextCloses_of_clash {D : Type proofD} {R : D→D→Prop}
    {yes no ctx : D} (hSign : yes≠no) (h : RawSignedContextClash R yes no ctx)
    (value : D→Prop) : RawSignedContextCloses R yes no value ctx := by
  intro hCtx
  obtain ⟨zr,nr,_,hz,hn,hzPair,hnPair⟩ := h
  exact (rawSignedRowHolds_no hSign hnPair).mp (hCtx nr hn)
    ((rawSignedRowHolds_yes hSign hzPair).mp (hCtx zr hz))

theorem rawSignedContextCloses_of_subset {D : Type proofD} {R : D→D→Prop}
    {yes no smaller larger : D} {value : D→Prop}
    (subset : ∀ row,R row smaller→R row larger)
    (h : RawSignedContextCloses R yes no value smaller) :
    RawSignedContextCloses R yes no value larger := by
  intro hL
  exact h (fun row hr=>hL row (subset row hr))

end AdmissibleHenkin
namespace DeltaFormula
open AdmissibleHenkin

/-- Bound the root-occurrence reads by the actual context. The positive
and negative rows share the exact same assignment packet. -/
def rawSignedContextClashF {n : ℕ} (yes no ctx : Fin n) : DeltaFormula n :=
  bExists ctx fun up zr =>
    bindActualPair zr fun lift mark x =>
      (DeltaFormula.equal mark (lift (up yes))).and
        (bExists (lift (up ctx)) fun lift' nr => actualPair nr (lift' (lift (up no))) (lift' x))

theorem realize_rawSignedContextClashF {D : Type proofD} (R : D→D→Prop)
    {n : ℕ} (yes no ctx : Fin n) (v : Fin n→D) :
    (rawSignedContextClashF yes no ctx).realize R v ↔
      RawSignedContextClash R (v yes) (v no) (v ctx) := by
  have positiveRead (row : D) :
      (bindActualPair (Fin.last n) (fun lift mark x =>
        (DeltaFormula.equal mark (lift (Fin.castSucc yes))).and
          (bExists (lift (Fin.castSucc ctx)) fun lift' nr =>
            actualPair nr (lift' (lift (Fin.castSucc no))) (lift' x)))).realize R (Fin.snoc v row) ↔
      ∃ x,ModelsSetPair R row (v yes) x ∧ ∃ neg,R neg (v ctx) ∧ ModelsSetPair R neg (v no) x := by
    let code : DeltaFormula (n+1) :=
      bindActualPair (Fin.last n) fun lift mark x =>
        (DeltaFormula.equal mark (lift (Fin.castSucc yes))).and
          (bExists (lift (Fin.castSucc ctx)) fun lift' nr =>
            actualPair nr (lift' (lift (Fin.castSucc no))) (lift' x))
    have read : code.realize R (Fin.snoc v row) ↔
        ∃ mark x,ModelsSetPair R ((Fin.snoc v row : Fin (n+1)→D) (Fin.last n)) mark x ∧ mark=v yes ∧
          ∃ neg,R neg (v ctx) ∧ ModelsSetPair R neg (v no) x := by
      unfold code
      refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
      intro s mark t x
      simp only [DeltaFormula.realize,realize_bExists,realize_actualPair,Fin.snoc_castSucc,Fin.snoc_last]
    simp only [Fin.snoc_last] at read
    change code.realize R (Fin.snoc v row) ↔ _
    rw [read]
    constructor
    · rintro ⟨m,x,hPair,rfl,rest⟩
      exact ⟨x,hPair,rest⟩
    · rintro ⟨x,hPair,rest⟩
      exact ⟨v yes,x,hPair,rfl,rest⟩
  rw [rawSignedContextClashF,realize_bExists,RawSignedContextClash]
  simp only [positiveRead]
  constructor
  · rintro ⟨p,hp,x,hPair,q,hq,hqPair⟩
    exact ⟨p,q,x,hp,hq,hPair,hqPair⟩
  · rintro ⟨p,q,x,hp,hq,hPair,hqPair⟩
    exact ⟨p,hp,x,hPair,q,hq,hqPair⟩

/-- Explicit structural weakening can select a child already physically
present in the child roster, and inspect its actual earlier context. -/
def rawSignedWeakeningF {n : ℕ} (ctx child children : Fin n) : DeltaFormula n :=
  (DeltaFormula.mem child children).and
    (bindActualPair child fun lift earlier _payload =>
      bAll earlier fun up row=>.mem row (up (lift ctx)))

theorem realize_rawSignedWeakeningF {D : Type proofD} (R : D→D→Prop)
    {n : ℕ} (ctx child children : Fin n) (v : Fin n→D) :
    (rawSignedWeakeningF ctx child children).realize R v ↔
      R (v child) (v children) ∧ ∃ earlier payload,
        ModelsSetPair R (v child) earlier payload ∧
        ∀ row,R row earlier→R row (v ctx) := by
  unfold rawSignedWeakeningF
  change _ ∧ (bindActualPair _ _).realize _ _ ↔ _
  refine and_congr_right' ?_
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro s earlier t payload
  simp only [DeltaFormula.realize,realize_bAll,Fin.snoc_castSucc,Fin.snoc_last]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawSignedContextCloses_of_clash
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawSignedContextClashF
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawSignedWeakeningF
