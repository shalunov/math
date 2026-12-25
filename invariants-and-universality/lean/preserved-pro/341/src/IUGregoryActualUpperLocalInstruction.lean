import IUGregoryActualUpperUnaryConjunctionBranches
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawUpperKeyLocalBranch {D : Type u} (R : D→D→Prop)
    (omega z o two three four root width domain graph out cert : D) : Prop :=
  ((∀ a,¬R a domain) ∧
     ((out=root ∧ RawAtomFrame R root z z two cert) ∨
       (DeltaFormula.actualUpperOrdinaryAtomWitnessF 0 1 2 3 4 5 6 7 8 9).realize R
         ![omega,z,o,two,three,four,width,root,out,cert])) ∨
  RawUpperUnaryKeyStep R false omega o root width domain graph out cert ∨
  RawUpperUnaryKeyStep R true omega two root width domain graph out cert ∨
  RawUpperConjunctionKeyStep R three root width domain graph out cert

def RawUpperKeyLocalInstruction {D : Type u} (R : D→D→Prop)
    (omega z o two three four key domain graph out cert : D) : Prop :=
  ∃ root width,ModelsSetPair R key root width ∧
    RawUpperKeyLocalBranch R omega z o two three four root width domain graph out cert

namespace DeltaFormula

def actualUpperOrdinaryAtomAtF {n : ℕ} (om z o two three four width root out cert : Fin n) : DeltaFormula n :=
  (actualUpperOrdinaryAtomWitnessF 0 1 2 3 4 5 6 7 8 9).relabelSlots ![om,z,o,two,three,four,width,root,out,cert]

theorem realize_actualUpperOrdinaryAtomAtF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (om z o two three four width root out cert : Fin n) (t : Fin n→D) :
    (actualUpperOrdinaryAtomAtF om z o two three four width root out cert).realize R t ↔
      (actualUpperOrdinaryAtomWitnessF 0 1 2 3 4 5 6 7 8 9).realize R
        ![t om,t z,t o,t two,t three,t four,t width,t root,t out,t cert] := by
  unfold actualUpperOrdinaryAtomAtF
  rw [realize_relabelSlots]
  have e : t ∘ (![om,z,o,two,three,four,width,root,out,cert] : Fin 10→Fin n) =
      ![t om,t z,t o,t two,t three,t four,t width,t root,t out,t cert] := by
    funext i
    fin_cases i <;> rfl
  rw [e]

def rawUpperKeyLocalBranchF {n : ℕ} (om z o two three four root width domain graph out cert : Fin n) :
    DeltaFormula n :=
  ((bAll domain (fun _ a=>(DeltaFormula.equal a a).neg)).and
    (((DeltaFormula.equal out root).and (rawAtomFrameF root z z two cert)).bOr
      (actualUpperOrdinaryAtomAtF om z o two three four width root out cert))).bOr
  ((rawUpperUnaryKeyStepF false om o root width domain graph out cert).bOr
    ((rawUpperUnaryKeyStepF true om two root width domain graph out cert).bOr
      (rawUpperConjunctionKeyStepF three root width domain graph out cert)))

theorem realize_rawUpperKeyLocalBranchF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (om z o two three four root width domain graph out cert : Fin n) (t : Fin n→D) :
    (rawUpperKeyLocalBranchF om z o two three four root width domain graph out cert).realize R t ↔
      RawUpperKeyLocalBranch R (t om) (t z) (t o) (t two) (t three) (t four)
        (t root) (t width) (t domain) (t graph) (t out) (t cert) := by
  simp [rawUpperKeyLocalBranchF,RawUpperKeyLocalBranch,realize_bOr,realize_bAll,DeltaFormula.realize,
    realize_rawAtomFrameF,realize_actualUpperOrdinaryAtomAtF,
    realize_rawUpperUnaryKeyStepF,realize_rawUpperConjunctionKeyStepF]

def rawUpperKeyLocalInstructionF {n : ℕ}
    (om z o two three four key domain graph out cert : Fin n) : DeltaFormula n :=
  bindActualPair key (fun a root width=>
    rawUpperKeyLocalBranchF (a om) (a z) (a o) (a two) (a three) (a four)
      root width (a domain) (a graph) (a out) (a cert))

theorem realize_rawUpperKeyLocalInstructionF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (om z o two three four key domain graph out cert : Fin n) (t : Fin n→D) :
    (rawUpperKeyLocalInstructionF om z o two three four key domain graph out cert).realize R t ↔
      RawUpperKeyLocalInstruction R (t om) (t z) (t o) (t two) (t three) (t four)
        (t key) (t domain) (t graph) (t out) (t cert) := by
  unfold rawUpperKeyLocalInstructionF RawUpperKeyLocalInstruction
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intros
  simp only [realize_rawUpperKeyLocalBranchF,Fin.snoc_castSucc,Fin.snoc_last]

def actualUpperRewriteInstructionF : DeltaFormula 6 :=
  bindActualNumeralF 0 0 (fun a z=>bindActualNumeralF 1 (a 0) (fun b o=>
    bindActualNumeralF 2 ((b ∘ a) 0) (fun c two=>bindActualNumeralF 3 ((c ∘ b ∘ a) 0) (fun d three=>
      bindActualNumeralF 4 ((d ∘ c ∘ b ∘ a) 0) (fun e four=>
        rawUpperKeyLocalInstructionF ((e ∘ d ∘ c ∘ b ∘ a) 0)
          ((e ∘ d ∘ c ∘ b) z) ((e ∘ d ∘ c) o) ((e ∘ d) two) (e three) four
          ((e ∘ d ∘ c ∘ b ∘ a) 1) ((e ∘ d ∘ c ∘ b ∘ a) 2) ((e ∘ d ∘ c ∘ b ∘ a) 3)
          ((e ∘ d ∘ c ∘ b ∘ a) 4) ((e ∘ d ∘ c ∘ b ∘ a) 5))))))

theorem realize_actualUpperRewriteInstructionF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (key dom graph out cert : ℕ) :
    actualUpperRewriteInstructionF.realize (rawMem E) ![omega,key,dom,graph,out,cert] ↔
      RawUpperKeyLocalInstruction (rawMem E) omega (nums 0) (nums 1) (nums 2) (nums 3) (nums 4)
        key dom graph out cert := by
  unfold actualUpperRewriteInstructionF
  rw [realize_bindActualNumeralF H ext 0 _ _ _ rfl,realize_bindActualNumeralF H ext 1 _ _ _ rfl,
    realize_bindActualNumeralF H ext 2 _ _ _ rfl,realize_bindActualNumeralF H ext 3 _ _ _ rfl,
    realize_bindActualNumeralF H ext 4 _ _ _ rfl]
  simp only [realize_rawUpperKeyLocalInstructionF,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last] <;> rfl

end DeltaFormula

theorem RawUpperKeyLocalInstruction.dependencies {D : Type u} {R : D→D→Prop}
    {om z o two three four key domain graph out cert : D}
    (h : RawUpperKeyLocalInstruction R om z o two three four key domain graph out cert) :
    ∀ k,R k domain→FreshPhysicalKeyChild R o two three k key := by
  intro k hk
  obtain ⟨root,width,hKey,branches⟩ := h
  rcases branches with ⟨empty,_⟩|neg|binder|conj
  · exact (empty k hk).elim
  · obtain ⟨child,w,next,hOld,hC,hDom,hW,_,_⟩ := neg
    have e := (hDom k).mp hk
    refine ⟨root,width,child,w,hKey,e.symm ▸ hC,Or.inl ⟨hOld,?_⟩⟩
    exact hW
  · obtain ⟨child,w,next,hOld,hC,hDom,hW,_,_⟩ := binder
    have e := (hDom k).mp hk
    refine ⟨root,width,child,w,hKey,e.symm ▸ hC,Or.inr (Or.inl ⟨hOld,?_⟩)⟩
    exact hW.2
  · obtain ⟨roster,hOld,keys,_,_⟩ := conj
    obtain ⟨child,hChild,hC⟩ := keys.1 k hk
    exact ⟨root,width,child,width,hKey,hC,Or.inr (Or.inr ⟨roster,hOld,hChild,rfl⟩)⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_actualUpperRewriteInstructionF
#print axioms InvariantsUniversality.GregoryFragment.RawUpperKeyLocalInstruction.dependencies
