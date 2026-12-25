import IUGregoryActualUpperLiteralReadComposites
import IUGregoryActualNativeTypedMarkCore

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawMarkedBinaryAnd {D : Type u} (R : D→D→Prop) (all left right root : D) : Prop :=
  ∃ rows,ModelsSetPair R root all rows ∧ ∀ a,R a rows ↔ a=left ∨ a=right

def RawMarkedImplication {D : Type u} (R : D→D→Prop) (neg all left right root : D) : Prop :=
  ∃ inner denied,ModelsSetPair R root neg inner ∧ ModelsSetPair R denied neg right ∧
    RawMarkedBinaryAnd R all left denied inner

def RawElementarityLogicShell {D : Type u} (R : D→D→Prop)
    (neg all guard left right body iffRoot ltr rtl : D) : Prop :=
  RawMarkedImplication R neg all left right ltr ∧
  RawMarkedImplication R neg all right left rtl ∧
  RawMarkedBinaryAnd R all ltr rtl iffRoot ∧
  RawMarkedImplication R neg all guard iffRoot body

namespace DeltaFormula

def rawMarkedBinaryAndF {n : ℕ} (all left right root : Fin n) : DeltaFormula n :=
  bindActualPair root (fun a tag rows=>
    (DeltaFormula.equal tag (a all)).and (twoSet rows (a left) (a right)))

theorem realize_rawMarkedBinaryAndF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (all left right root : Fin n) (t : Fin n→D) :
    (rawMarkedBinaryAndF all left right root).realize R t ↔
      RawMarkedBinaryAnd R (t all) (t left) (t right) (t root) := by
  unfold rawMarkedBinaryAndF RawMarkedBinaryAnd
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag rows=>
    tag=t all ∧ ∀ a,R a rows ↔ a=t left ∨ a=t right) ?_).trans ?_
  · intros
    simp only [DeltaFormula.realize,realize_twoSet,Fin.snoc_castSucc,Fin.snoc_last]
  · constructor
    · rintro ⟨tag,rows,hP,rfl,hR⟩
      exact ⟨rows,hP,hR⟩
    · rintro ⟨rows,hP,hR⟩
      exact ⟨t all,rows,hP,rfl,hR⟩

def rawMarkedDeniedInF {n : ℕ} (neg all left right inner : Fin n) : DeltaFormula n :=
  bindActualPair inner (fun a tag rows=>
    (DeltaFormula.equal tag (a all)).and
      (bExists rows (fun b denied=>
        (actualPair denied ((b ∘ a) neg) ((b ∘ a) right)).and
          (twoSet (b rows) ((b ∘ a) left) denied))))

theorem realize_rawMarkedDeniedInF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (neg all left right inner : Fin n) (t : Fin n→D) :
    (rawMarkedDeniedInF neg all left right inner).realize R t ↔
      ∃ denied,ModelsSetPair R denied (t neg) (t right) ∧
        RawMarkedBinaryAnd R (t all) (t left) denied (t inner) := by
  unfold rawMarkedDeniedInF RawMarkedBinaryAnd
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag rows=>
    tag=t all ∧ ∃ denied,R denied rows ∧ ModelsSetPair R denied (t neg) (t right) ∧
      (∀ a,R a rows ↔ a=t left ∨ a=denied)) ?_).trans ?_
  · intros
    simp only [DeltaFormula.realize,realize_bExists,realize_actualPair,realize_twoSet,
      Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
  · constructor
    · rintro ⟨tag,rows,hP,rfl,y,_,hY,hR⟩
      exact ⟨y,hY,rows,hP,hR⟩
    · rintro ⟨y,hY,rows,hP,hR⟩
      exact ⟨t all,rows,hP,rfl,y,(hR y).mpr (Or.inr rfl),hY,hR⟩

def rawMarkedImplicationF {n : ℕ} (neg all left right root : Fin n) : DeltaFormula n :=
  bindActualPair root (fun a tag inner=>
    (DeltaFormula.equal tag (a neg)).and (rawMarkedDeniedInF (a neg) (a all) (a left) (a right) inner))

theorem realize_rawMarkedImplicationF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (neg all left right root : Fin n) (t : Fin n→D) :
    (rawMarkedImplicationF neg all left right root).realize R t ↔
      RawMarkedImplication R (t neg) (t all) (t left) (t right) (t root) := by
  unfold rawMarkedImplicationF RawMarkedImplication
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun tag inner=>
    tag=t neg ∧ ∃ denied,ModelsSetPair R denied (t neg) (t right) ∧
      RawMarkedBinaryAnd R (t all) (t left) denied inner) ?_).trans ?_
  · intros
    simp only [DeltaFormula.realize,realize_rawMarkedDeniedInF,Fin.snoc_castSucc,Fin.snoc_last]
  · constructor
    · rintro ⟨tag,inner,hP,rfl,x,hX,hInner⟩
      exact ⟨inner,x,hP,hX,hInner⟩
    · rintro ⟨inner,x,hP,hX,hInner⟩
      exact ⟨t neg,inner,hP,rfl,x,hX,hInner⟩

def rawElementarityLogicShellF {n : ℕ} (neg all guard left right body iffRoot ltr rtl : Fin n) : DeltaFormula n :=
  (rawMarkedImplicationF neg all left right ltr).and ((rawMarkedImplicationF neg all right left rtl).and
    ((rawMarkedBinaryAndF all ltr rtl iffRoot).and (rawMarkedImplicationF neg all guard iffRoot body)))

theorem realize_rawElementarityLogicShellF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (neg all guard left right body iffRoot ltr rtl : Fin n) (t : Fin n→D) :
    (rawElementarityLogicShellF neg all guard left right body iffRoot ltr rtl).realize R t ↔
      RawElementarityLogicShell R (t neg) (t all) (t guard) (t left) (t right)
        (t body) (t iffRoot) (t ltr) (t rtl) := by
  simp only [rawElementarityLogicShellF,RawElementarityLogicShell,DeltaFormula.realize,
    realize_rawMarkedImplicationF,realize_rawMarkedBinaryAndF]

end DeltaFormula

theorem actual_marked_binary_and {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (all left right : D) :
    ∃ root,RawMarkedBinaryAnd R all left right root := by
  obtain ⟨p,h⟩ := pair left right
  obtain ⟨_,rows,_,hm,_⟩ := h
  obtain ⟨root,hR⟩ := pair all rows
  exact ⟨root,rows,hR,hm⟩

theorem actual_marked_implication {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (neg all left right : D) :
    ∃ root,RawMarkedImplication R neg all left right root := by
  obtain ⟨denied,hDenied⟩ := pair neg right
  obtain ⟨inner,hInner⟩ := actual_marked_binary_and pair all left denied
  obtain ⟨root,hRoot⟩ := pair neg inner
  exact ⟨root,inner,denied,hRoot,hDenied,hInner⟩

theorem actual_elementarity_logic_shell {D : Type u} {R : D→D→Prop}
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (neg all guard left right : D) :
    ∃ body iffRoot ltr rtl,RawElementarityLogicShell R neg all guard left right body iffRoot ltr rtl := by
  obtain ⟨ltr,hl⟩ := actual_marked_implication pair neg all left right
  obtain ⟨rtl,hr⟩ := actual_marked_implication pair neg all right left
  obtain ⟨iffRoot,hi⟩ := actual_marked_binary_and pair all ltr rtl
  obtain ⟨body,hb⟩ := actual_marked_implication pair neg all guard iffRoot
  exact ⟨body,iffRoot,ltr,rtl,hl,hr,hi,hb⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawElementarityLogicShellF
