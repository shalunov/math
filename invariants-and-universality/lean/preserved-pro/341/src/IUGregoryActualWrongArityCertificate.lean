import IUGregoryActualDiagonalAtom
import IUGregoryActualNumeralBind
import IUGregoryFinitePairArityExternalStock

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawWrongArityNegativeAtom {D : Type u} (R : D→D→Prop)
    (digit : ℕ→D) (width root : D) : Prop :=
  ∃ l<5,width≠digit (finitePairArity l) ∧
    ∃ body,ModelsSetPair R root (digit 1) body ∧ RawDiagonalAtom R (digit 0) (digit (l+1)) width body

def RawClosedWrongArityCertificate {D : Type u} (R : D→D→Prop)
    (digit : ℕ→D) (omega root witness rows : D) : Prop :=
  ∃ top input,ModelsSetPair R witness top input ∧ R top omega ∧
    ∃ bound,R bound omega ∧ (∀ x,R x bound ↔ R x top ∨ x=top) ∧
      RawFiniteUniversalTrace R (digit 0) top bound (digit 1) (digit 2) input root rows ∧
      RawWrongArityNegativeAtom R digit top input

namespace DeltaFormula

def rawWrongArityCaseF {n : ℕ} (l : ℕ) (om atom neg width root : Fin n) : DeltaFormula n :=
  bindActualNumeralF (l+1) om (fun up sym =>
    bindActualNumeralF (finitePairArity l) (up om) (fun lift ar =>
      ((DeltaFormula.equal (lift (up width)) ar).neg).and
        (rawNegDiagonalAtomF (lift (up atom)) (lift (up neg)) (lift sym)
          (lift (up width)) (lift (up root)))))

theorem realize_rawWrongArityCaseF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (l : ℕ) {n : ℕ} (om atom neg width root : Fin n) (t : Fin n→ℕ) (hOm : t om=omega) :
    (rawWrongArityCaseF l om atom neg width root).realize (rawMem E) t ↔
      t width≠nums (finitePairArity l) ∧
        ∃ body,ModelsSetPair (rawMem E) (t root) (t neg) body ∧
          RawDiagonalAtom (rawMem E) (t atom) (nums (l+1)) (t width) body := by
  unfold rawWrongArityCaseF
  rw [realize_bindActualNumeralF H ext (l+1) om _ t hOm]
  rw [realize_bindActualNumeralF H ext (finitePairArity l) om.castSucc _
    (Fin.snoc t (nums (l+1))) (by simpa only [Fin.snoc_castSucc] using hOm)]
  simp only [DeltaFormula.realize,realize_rawNegDiagonalAtomF,Fin.snoc_castSucc,Fin.snoc_last]

def rawWrongArityNegativeAtomF {n : ℕ} (om atom neg width root : Fin n) : DeltaFormula n :=
  (rawWrongArityCaseF 0 om atom neg width root).bOr
    ((rawWrongArityCaseF 1 om atom neg width root).bOr
     ((rawWrongArityCaseF 2 om atom neg width root).bOr
      ((rawWrongArityCaseF 3 om atom neg width root).bOr (rawWrongArityCaseF 4 om atom neg width root))))

theorem realize_rawWrongArityNegativeAtomF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    {n : ℕ} (om atom neg width root : Fin n) (t : Fin n→ℕ)
    (hOm : t om=omega) (hAtom : t atom=nums 0) (hNeg : t neg=nums 1) :
    (rawWrongArityNegativeAtomF om atom neg width root).realize (rawMem E) t ↔
      RawWrongArityNegativeAtom (rawMem E) nums (t width) (t root) := by
  simp only [rawWrongArityNegativeAtomF,realize_bOr,
    realize_rawWrongArityCaseF H ext _ om atom neg width root t hOm,hAtom,hNeg]
  constructor
  · rintro (h0|h1|h2|h3|h4)
    · exact ⟨0,by decide,h0⟩
    · exact ⟨1,by decide,h1⟩
    · exact ⟨2,by decide,h2⟩
    · exact ⟨3,by decide,h3⟩
    · exact ⟨4,by decide,h4⟩
  · rintro ⟨l,hl,h⟩
    have alternatives : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by omega
    rcases alternatives with rfl|rfl|rfl|rfl|rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

def rawClosedWrongArityTraceF {n : ℕ} (om top input root rows : Fin n) : DeltaFormula n :=
  bindActualNumeralF 0 om (fun up zero =>
    bindActualNumeralF 1 (up om) (fun lift neg =>
      bindActualNumeralF 2 (lift (up om)) (fun lift' binder =>
        let press := lift' ∘ lift ∘ up
        bExists (press om) (fun fin bound =>
          let read := fin ∘ press
          (actualNumeralSuccessorF (read top) bound).and
            ((rawFiniteUniversalTraceF (fin (lift' (lift zero))) (read top) bound (fin (lift' neg))
                (fin binder) (read input) (read root) (read rows)).and
              (rawWrongArityNegativeAtomF (read om) (fin (lift' (lift zero))) (fin (lift' neg))
                (read top) (read input)))))))

theorem realize_rawClosedWrongArityTraceF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    {n : ℕ} (om top input root rows : Fin n) (t : Fin n→ℕ) (hOm : t om=omega) :
    (rawClosedWrongArityTraceF om top input root rows).realize (rawMem E) t ↔
      ∃ bound,rawMem E bound omega ∧ (∀ x,rawMem E x bound ↔ rawMem E x (t top) ∨ x=t top) ∧
        RawFiniteUniversalTrace (rawMem E) (nums 0) (t top) bound (nums 1) (nums 2)
          (t input) (t root) (t rows) ∧ RawWrongArityNegativeAtom (rawMem E) nums (t top) (t input) := by
  unfold rawClosedWrongArityTraceF
  let t0 : Fin (n+1) → ℕ := Fin.snoc t (nums 0)
  let t1 : Fin (n+2) → ℕ := Fin.snoc t0 (nums 1)
  let t2 : Fin (n+3) → ℕ := Fin.snoc t1 (nums 2)
  rw [realize_bindActualNumeralF H ext 0 om _ t hOm]
  rw [realize_bindActualNumeralF H ext 1 om.castSucc _ t0
    (by simpa only [t0,Fin.snoc_castSucc] using hOm)]
  rw [realize_bindActualNumeralF H ext 2 om.castSucc.castSucc _ t1
    (by simpa only [t1,t0,Fin.snoc_castSucc] using hOm)]
  simp only [realize_bExists,DeltaFormula.realize,realize_actualNumeralSuccessorF,
    realize_rawFiniteUniversalTraceF,t1,t0,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last,hOm]
  apply exists_congr
  intro bound
  have final := realize_rawWrongArityNegativeAtomF H ext
    om.castSucc.castSucc.castSucc.castSucc
    (Fin.last n).castSucc.castSucc.castSucc
    (Fin.last (n+1)).castSucc.castSucc
    top.castSucc.castSucc.castSucc.castSucc input.castSucc.castSucc.castSucc.castSucc
    (Fin.snoc t2 bound)
    (by simpa only [t2,t1,t0,Fin.snoc_castSucc] using hOm)
    (by simp only [t2,t1,t0,Fin.snoc_castSucc,Fin.snoc_last])
    (by simp only [t2,t1,t0,Fin.snoc_castSucc,Fin.snoc_last])
  simp only [t2,t1,t0,Fin.snoc_castSucc,Fin.snoc_last] at final
  exact and_congr_right' (and_congr_right' (and_congr_right' final))

/-- The one actual width-zero theory program. Its parameter is
the actual omega object; both success outputs are raw witnesses
inside the same normalized admissible structure. -/
def closedWrongArityTheoryF : DeltaFormula 5 :=
  (isActualNumeralF 0 0 1).and
    (bindActualPair 3 (fun up top input=>
      (DeltaFormula.mem top (up 0)).and (rawClosedWrongArityTraceF (up 0) top input (up 2) (up 4))))

theorem realize_closedWrongArityTheoryF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (width root witness rows : ℕ) :
    closedWrongArityTheoryF.realize (rawMem E) ![omega,width,root,witness,rows] ↔
      width=nums 0 ∧ RawClosedWrongArityCertificate (rawMem E) nums omega root witness rows := by
  simp only [closedWrongArityTheoryF,DeltaFormula.realize]
  refine and_congr (realize_isActualNumeralF H ext 0 0 1 ![omega,width,root,witness,rows] rfl) ?_
  unfold RawClosedWrongArityCertificate
  refine (realize_bindActualPair_of_exactRead (rawMem E) _ _ _
    (fun top input=>rawMem E top omega ∧
      ∃ bound,rawMem E bound omega ∧ (∀ x,rawMem E x bound ↔ rawMem E x top ∨ x=top) ∧
        RawFiniteUniversalTrace (rawMem E) (nums 0) top bound (nums 1) (nums 2) input root rows ∧
        RawWrongArityNegativeAtom (rawMem E) nums top input) ?_).trans ?_
  · intro ss top rr input
    simp only [DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last]
    refine and_congr_right' ?_
    exact realize_rawClosedWrongArityTraceF H ext _ _ _ _ _ _ rfl
  · rfl

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_closedWrongArityTheoryF
