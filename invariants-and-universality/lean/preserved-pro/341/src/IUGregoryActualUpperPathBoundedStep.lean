import IUGregoryActualUpperLiteralBinderConjunction

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawUpperPathInnerStep {D : Type u} (R : D→D→Prop) (tuple : Bool)
    (omega z o two three input k old oldWidth oldSlot root width slot leaf : D) : Prop :=
  R width omega ∧ R slot width ∧ oldSlot=width ∧
  (∀ x,R x oldWidth ↔ R x width ∨ x=width) ∧
  RawUpperAndExists R two three root old leaf ∧
  if tuple then
    ∃ x,RawRunValue R input k x ∧ R x width ∧ ∃ g,
      RawAtomFrame R leaf z three three g ∧ RawLiteralFiniteGraph R [(z,width),(o,x),(two,slot)] g
  else
    ∃ g,RawAtomFrame R leaf z two two g ∧ RawLiteralFiniteGraph R [(z,width),(o,slot)] g

def RawUpperPathStep {D : Type u} (R : D→D→Prop) (tuple : Bool)
    (omega z o two three input k old new leaf : D) : Prop :=
  ∃ prev pk prevWidth prevSlot root p width slot,
    ModelsSetPair R old prev pk ∧ ModelsSetPair R pk prevWidth prevSlot ∧
    ModelsSetPair R new root p ∧ ModelsSetPair R p width slot ∧
    RawUpperPathInnerStep R tuple omega z o two three input k prev prevWidth prevSlot root width slot leaf

namespace DeltaFormula

def rawUpperPathLeafF {n : ℕ} (tuple : Bool)
    (z o two three input k width slot leaf : Fin n) : DeltaFormula n :=
  if tuple then
    bindRunValueF input k (fun a x=>
      (DeltaFormula.mem x (a width)).and
        (rawLiteralFiniteAtomF (a z) (a leaf) (a three) (a three)
          [(a z,a width),(a o,x),(a two,a slot)]))
  else rawLiteralFiniteAtomF z leaf two two [(z,width),(o,slot)]

theorem realize_rawUpperPathLeafF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (tuple : Bool) (z o two three input k width slot leaf : Fin n) (t : Fin n→D) :
    (rawUpperPathLeafF tuple z o two three input k width slot leaf).realize R t ↔
      if tuple then
        ∃ x,RawRunValue R (t input) (t k) x ∧ R x (t width) ∧ ∃ g,
          RawAtomFrame R (t leaf) (t z) (t three) (t three) g ∧
            RawLiteralFiniteGraph R [(t z,t width),(t o,x),(t two,t slot)] g
      else ∃ g,RawAtomFrame R (t leaf) (t z) (t two) (t two) g ∧
        RawLiteralFiniteGraph R [(t z,t width),(t o,t slot)] g := by
  cases tuple with
  | false =>
    simpa only [rawUpperPathLeafF,ite_eq_right Bool.false_ne_true,List.map_cons,List.map_nil] using
      realize_rawLiteralFiniteAtomF R z leaf two two [(z,width),(o,slot)] t
  | true =>
    simp only [rawUpperPathLeafF,if_true]
    refine realize_bindRunValueF R _ _ _ _ _ ?_
    intro row ss a rr x
    simp only [DeltaFormula.realize,realize_rawLiteralFiniteAtomF,Fin.snoc_castSucc,Fin.snoc_last,
      List.map_cons,List.map_nil]

def rawUpperPathInnerStepF {n : ℕ} (tuple : Bool)
    (omega z o two three input k old oldWidth oldSlot root width slot leaf : Fin n) : DeltaFormula n :=
  (DeltaFormula.mem width omega).and ((DeltaFormula.mem slot width).and
    ((DeltaFormula.equal oldSlot width).and ((actualNumeralSuccessorF width oldWidth).and
      ((rawUpperAndExistsF two three root old leaf).and
        (rawUpperPathLeafF tuple z o two three input k width slot leaf)))))

theorem realize_rawUpperPathInnerStepF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (tuple : Bool) (omega z o two three input k old oldWidth oldSlot root width slot leaf : Fin n)
    (t : Fin n→D) :
    (rawUpperPathInnerStepF tuple omega z o two three input k old oldWidth oldSlot root width slot leaf).realize R t ↔
      RawUpperPathInnerStep R tuple (t omega) (t z) (t o) (t two) (t three) (t input)
        (t k) (t old) (t oldWidth) (t oldSlot) (t root) (t width) (t slot) (t leaf) := by
  simp only [rawUpperPathInnerStepF,RawUpperPathInnerStep,DeltaFormula.realize,
    realize_actualNumeralSuccessorF,realize_rawUpperAndExistsF,realize_rawUpperPathLeafF]

def rawUpperPathStepFieldsF {n : ℕ} (tuple : Bool)
    (omega z o two three input k old new leaf : Fin n) : DeltaFormula n :=
  bindRawValuationKeyF old (fun a prev _ prevWidth prevSlot=>
    bindRawValuationKeyF (a new) (fun b root _ width slot=>
      rawUpperPathInnerStepF tuple ((b ∘ a) omega) ((b ∘ a) z) ((b ∘ a) o) ((b ∘ a) two)
        ((b ∘ a) three) ((b ∘ a) input) ((b ∘ a) k) (b prev) (b prevWidth) (b prevSlot) root
        width slot ((b ∘ a) leaf)))

theorem realize_rawUpperPathStepFieldsF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (tuple : Bool) (om z o two three input k old new leaf : Fin n) (t : Fin n→D) :
    (rawUpperPathStepFieldsF tuple om z o two three input k old new leaf).realize R t ↔
      RawUpperPathStep R tuple (t om) (t z) (t o) (t two) (t three)
        (t input) (t k) (t old) (t new) (t leaf) := by
  unfold rawUpperPathStepFieldsF RawUpperPathStep
  refine (realize_bindRawValuationKeyF R _ _ _ (fun prev pk prevWidth prevSlot=>
    ∃ root p width slot,ModelsSetPair R (t new) root p ∧ ModelsSetPair R p width slot ∧
      RawUpperPathInnerStep R tuple (t om) (t z) (t o) (t two) (t three) (t input)
        (t k) prev prevWidth prevSlot root width slot (t leaf)) ?_).trans ?_
  · intro ss prev rr pk ss' prevWidth rr' prevSlot
    refine (realize_bindRawValuationKeyF R _ _ _ (fun root _ width slot=>RawUpperPathInnerStep R tuple (t om) (t z) (t o) (t two) (t three) (t input) (t k) prev prevWidth prevSlot root width slot (t leaf)) ?_).trans ?_
    · intros
      simp only [realize_rawUpperPathInnerStepF,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
    · simp only [Fin.snoc_castSucc]
  · constructor
    · rintro ⟨prev,pk,pw,ps,hP,hS,root,p,w,x,hNew,hW,check⟩
      exact ⟨prev,pk,pw,ps,root,p,w,x,hP,hS,hNew,hW,check⟩
    · rintro ⟨prev,pk,pw,ps,root,p,w,x,hP,hS,hNew,hW,check⟩
      exact ⟨prev,pk,pw,ps,hP,hS,root,p,w,x,hNew,hW,check⟩

def rawUpperPathStepF (tuple : Bool) : DeltaFormula 6 :=
  bindActualNumeralF 0 0 (fun a z=>bindActualNumeralF 1 (a 0) (fun b o=>
    bindActualNumeralF 2 ((b ∘ a) 0) (fun c two=>
      bindActualNumeralF 3 ((c ∘ b ∘ a) 0) (fun d three=>
        rawUpperPathStepFieldsF tuple ((d ∘ c ∘ b ∘ a) 0) ((d ∘ c ∘ b) z) ((d ∘ c) o)
          (d two) three ((d ∘ c ∘ b ∘ a) 1) ((d ∘ c ∘ b ∘ a) 2)
          ((d ∘ c ∘ b ∘ a) 3) ((d ∘ c ∘ b ∘ a) 4) ((d ∘ c ∘ b ∘ a) 5)))))

theorem realize_rawUpperPathStepF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (tuple : Bool) (input j old new leaf : ℕ) :
    (rawUpperPathStepF tuple).realize (rawMem E) ![omega,input,j,old,new,leaf] ↔
      RawUpperPathStep (rawMem E) tuple omega (nums 0) (nums 1) (nums 2) (nums 3) input j old new leaf := by
  unfold rawUpperPathStepF
  rw [realize_bindActualNumeralF H ext 0 _ _ _ rfl,realize_bindActualNumeralF H ext 1 _ _ _ rfl,
    realize_bindActualNumeralF H ext 2 _ _ _ rfl,realize_bindActualNumeralF H ext 3 _ _ _ rfl]
  simp only [realize_rawUpperPathStepFieldsF,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last] <;> rfl

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawUpperPathStepF
