import IUGregoryActualRawFiniteSyntaxObjects
import IUGregoryActualDirectFalseTapeAtomic
import IUGregoryActualNumeralBind
import IUGregoryActualBoundedRunChart
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- Real bounded primitive-recursion record on the standard finite
ordinal ending at i. It never admits an external arithmetic graph
or unexpected input row. Each local row must actually show a
certified predecessor computation inside the same packet. -/
def RawNumeralIteration {D : Type u} (R : D→D→Prop) (step : DeltaFormula 6)
    (omega parameter zero start index out packet : D) : Prop :=
  ∃ domain fields graph proofs,
    ModelsSetPair R packet domain fields ∧ ModelsSetPair R fields graph proofs ∧
    (∀ x,R x domain ↔ R x index ∨ x=index) ∧
    RawRunGraphOn R domain graph ∧ RawRunValue R graph index out ∧
    ∀ row,R row graph→∃ i value,ModelsSetPair R row i value ∧
      ((i=zero ∧ value=start) ∨
       ∃ pred,R pred domain ∧ (∀ x,R x i ↔ R x pred ∨ x=pred) ∧
        ∃ previous,RawRunValue R graph pred previous ∧
          ∃ cert,R cert proofs ∧ step.realize R ![omega,parameter,pred,previous,value,cert])

namespace DeltaFormula

def numeralIterationStepF {n : ℕ} (step : DeltaFormula 6)
    (omega parameter pred previous next cert : Fin n) : DeltaFormula n :=
  step.relabelSlots ![omega,parameter,pred,previous,next,cert]

theorem realize_numeralIterationStepF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (step : DeltaFormula 6) (omega parameter pred previous next cert : Fin n) (t : Fin n→D) :
    (numeralIterationStepF step omega parameter pred previous next cert).realize R t ↔
      step.realize R ![t omega,t parameter,t pred,t previous,t next,t cert] := by
  unfold numeralIterationStepF
  rw [realize_relabelSlots]
  have h : t ∘ (![omega,parameter,pred,previous,next,cert] : Fin 6→Fin n) =
      ![t omega,t parameter,t pred,t previous,t next,t cert] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

def rawNumeralIterationAdvanceF {n : ℕ} (step : DeltaFormula 6)
    (omega param domain graph proofs i value : Fin n) : DeltaFormula n :=
  bExists domain (fun a pred=>
    (actualNumeralSuccessorF pred (a i)).and
      (bindRunValueF (a graph) pred (fun b previous=>
        bExists ((b ∘ a) proofs) (fun c cert=>numeralIterationStepF step
          ((c ∘ b ∘ a) omega) ((c ∘ b ∘ a) param) ((c ∘ b) pred) (c previous) ((c ∘ b ∘ a) value) cert))))

theorem realize_rawNumeralIterationAdvanceF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (step : DeltaFormula 6) (omega param domain graph proofs i value : Fin n) (t : Fin n→D) :
    (rawNumeralIterationAdvanceF step omega param domain graph proofs i value).realize R t ↔
      ∃ pred,R pred (t domain) ∧ (∀ x,R x (t i) ↔ R x pred ∨ x=pred) ∧
        ∃ previous,RawRunValue R (t graph) pred previous ∧
          ∃ cert,R cert (t proofs) ∧ step.realize R ![t omega,t param,pred,previous,t value,cert] := by
  unfold rawNumeralIterationAdvanceF
  simp only [realize_bExists,DeltaFormula.realize,realize_actualNumeralSuccessorF,
    Fin.snoc_castSucc,Fin.snoc_last]
  refine exists_congr (fun pred=>and_congr_right' (and_congr_right' ?_))
  refine (realize_bindRunValueF R _ _ _ _
    (fun previous=>∃ cert,R cert (t proofs) ∧ step.realize R ![t omega,t param,pred,previous,t value,cert]) ?_).trans ?_
  · intro row s x r y
    simp only [realize_bExists,realize_numeralIterationStepF,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  · simp only [Fin.snoc_castSucc,Fin.snoc_last]

def rawNumeralIterationRowsF {n : ℕ} (step : DeltaFormula 6)
    (omega param zero start domain graph proofs : Fin n) : DeltaFormula n :=
  bAll graph (fun a row=>bindActualPair row (fun b i val=>
    ((DeltaFormula.equal i ((b ∘ a) zero)).and (.equal val ((b ∘ a) start))).bOr
      (rawNumeralIterationAdvanceF step ((b ∘ a) omega) ((b ∘ a) param) ((b ∘ a) domain)
        ((b ∘ a) graph) ((b ∘ a) proofs) i val)))

theorem realize_rawNumeralIterationRowsF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (step : DeltaFormula 6) (omega param zero start domain graph proofs : Fin n) (t : Fin n→D) :
    (rawNumeralIterationRowsF step omega param zero start domain graph proofs).realize R t ↔
      ∀ row,R row (t graph)→∃ i value,ModelsSetPair R row i value ∧
        ((i=t zero ∧ value=t start) ∨
         ∃ pred,R pred (t domain) ∧ (∀ x,R x i ↔ R x pred ∨ x=pred) ∧
          ∃ previous,RawRunValue R (t graph) pred previous ∧
            ∃ cert,R cert (t proofs) ∧ step.realize R ![t omega,t param,pred,previous,value,cert]) := by
  unfold rawNumeralIterationRowsF
  rw [realize_bAll]
  refine forall_congr' (fun row=>imp_congr_right (fun _=>?_ ))
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun i value=>
    (i=t zero ∧ value=t start) ∨ ∃ pred,R pred (t domain) ∧
      (∀ x,R x i ↔ R x pred ∨ x=pred) ∧ ∃ previous,RawRunValue R (t graph) pred previous ∧
      ∃ cert,R cert (t proofs) ∧ step.realize R ![t omega,t param,pred,previous,value,cert]) ?_).trans ?_
  · intro s i r value
    simp only [realize_bOr,DeltaFormula.realize,realize_rawNumeralIterationAdvanceF,Function.comp_apply,
      Fin.snoc_castSucc,Fin.snoc_last]
  · simp only [Fin.snoc_last]

def rawNumeralIterationF {n : ℕ} (step : DeltaFormula 6)
    (omega param zero start index out packet : Fin n) : DeltaFormula n :=
  bindActualPair packet (fun a domain fields=>bindActualPair fields (fun b graph proofs=>
    (actualNumeralSuccessorF ((b ∘ a) index) (b domain)).and
      ((rawRunGraphOn (b domain) graph).and
        ((rawRunValue graph ((b ∘ a) index) ((b ∘ a) out)).and
          (rawNumeralIterationRowsF step ((b ∘ a) omega) ((b ∘ a) param) ((b ∘ a) zero)
            ((b ∘ a) start) (b domain) graph proofs)))))

theorem realize_rawNumeralIterationF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (step : DeltaFormula 6) (omega param zero start index out packet : Fin n) (t : Fin n→D) :
    (rawNumeralIterationF step omega param zero start index out packet).realize R t ↔
      RawNumeralIteration R step (t omega) (t param) (t zero) (t start) (t index) (t out) (t packet) := by
  unfold rawNumeralIterationF RawNumeralIteration
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun domain fields=>
    ∃ graph proofs,ModelsSetPair R fields graph proofs ∧
      (∀ x,R x domain ↔ R x (t index) ∨ x=t index) ∧
      RawRunGraphOn R domain graph ∧ RawRunValue R graph (t index) (t out) ∧
      ∀ row,R row graph→∃ i value,ModelsSetPair R row i value ∧
        ((i=t zero ∧ value=t start) ∨
         ∃ pred,R pred domain ∧ (∀ x,R x i ↔ R x pred ∨ x=pred) ∧
           ∃ previous,RawRunValue R graph pred previous ∧
             ∃ cert,R cert proofs ∧ step.realize R ![t omega,t param,pred,previous,value,cert])) ?_).trans ?_
  · intro s domain r fields
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun graph proofs=>
      (∀ x,R x domain ↔ R x (t index) ∨ x=t index) ∧
      RawRunGraphOn R domain graph ∧ RawRunValue R graph (t index) (t out) ∧
      ∀ row,R row graph→∃ i value,ModelsSetPair R row i value ∧
        ((i=t zero ∧ value=t start) ∨
         ∃ pred,R pred domain ∧ (∀ x,R x i ↔ R x pred ∨ x=pred) ∧
           ∃ previous,RawRunValue R graph pred previous ∧
             ∃ cert,R cert proofs ∧ step.realize R ![t omega,t param,pred,previous,value,cert])) ?_).trans ?_
    · intro s' graph r' proofs
      simp only [DeltaFormula.realize,realize_actualNumeralSuccessorF,realize_rawRunGraphOn,realize_rawRunValue,
        realize_rawNumeralIterationRowsF,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
    · simp only [Fin.snoc_last]
  · constructor
    · rintro ⟨dom,f,hP,g,c,hF,hs,hG,hVal,hRows⟩
      exact ⟨dom,f,g,c,hP,hF,hs,hG,hVal,hRows⟩
    · rintro ⟨dom,f,g,c,hP,hF,hs,hG,hVal,hRows⟩
      exact ⟨dom,f,hP,g,c,hF,hs,hG,hVal,hRows⟩

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNumeralIterationF
