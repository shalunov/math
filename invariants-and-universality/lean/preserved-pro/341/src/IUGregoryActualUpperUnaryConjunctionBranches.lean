import IUGregoryActualUpperOrdinaryAtomWitness
import IUGregoryActualRecursiveConnectiveBranches
import IUGregoryActualFreshDepthKeyChildren

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- One exact lifted child of a unary upper rewrite. A negation
keeps the width; a binder uses the actual successor ordinal of the
old width. Both branches read the same one child from the graph. -/
def RawUpperUnaryKeyStep {D : Type u} (R : D→D→Prop) (binder : Bool)
    (omega tag root width domain graph out key : D) : Prop :=
  ∃ child nextWidth next,ModelsSetPair R root tag child ∧
    ModelsSetPair R key child nextWidth ∧ (∀ k,R k domain ↔ k=key) ∧
    (if binder then R nextWidth omega ∧ (∀ a,R a nextWidth ↔ R a width ∨ a=width)
      else nextWidth=width) ∧ RawRunValue R graph key next ∧ ModelsSetPair R out tag next

def RawUpperConjunctionKeyStep {D : Type u} (R : D→D→Prop)
    (tag root width domain graph out outputChildren : D) : Prop :=
  ∃ roster,ModelsSetPair R root tag roster ∧ RawSameAssignmentKeyBank R roster width domain ∧
    RawRunImage R graph outputChildren ∧ ModelsSetPair R out tag outputChildren

namespace DeltaFormula

def rawUpperUnaryWidthF {n : ℕ} (binder : Bool) (omega width nextWidth : Fin n) : DeltaFormula n :=
  if binder then (DeltaFormula.mem nextWidth omega).and (actualNumeralSuccessorF width nextWidth)
  else .equal nextWidth width

theorem realize_rawUpperUnaryWidthF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (binder : Bool) (om width nextWidth : Fin n) (t : Fin n→D) :
    (rawUpperUnaryWidthF binder om width nextWidth).realize R t ↔
      if binder then R (t nextWidth) (t om) ∧ (∀ a,R a (t nextWidth) ↔ R a (t width) ∨ a=t width)
      else t nextWidth=t width := by
  cases binder <;> simp only [rawUpperUnaryWidthF,ite_true,ite_eq_right Bool.false_ne_true,DeltaFormula.realize,realize_actualNumeralSuccessorF]

def rawUpperUnaryChildF {n : ℕ} (binder : Bool) (omega tag child width graph out key : Fin n) : DeltaFormula n :=
  bindActualPair key (fun a x nextWidth=>
    ((DeltaFormula.equal x (a child)).and (rawUpperUnaryWidthF binder (a omega) (a width) nextWidth)).and
      (bindRunValueF (a graph) (a key) (fun b y=>actualPair ((b ∘ a) out) ((b ∘ a) tag) y)))

theorem realize_rawUpperUnaryChildF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (binder : Bool) (om tag child width graph out key : Fin n) (t : Fin n→D) :
    (rawUpperUnaryChildF binder om tag child width graph out key).realize R t ↔
      ∃ nextWidth next,ModelsSetPair R (t key) (t child) nextWidth ∧
        (if binder then R nextWidth (t om) ∧ (∀ a,R a nextWidth ↔ R a (t width) ∨ a=t width)
          else nextWidth=t width) ∧ RawRunValue R (t graph) (t key) next ∧
          ModelsSetPair R (t out) (t tag) next := by
  unfold rawUpperUnaryChildF
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun x nextWidth=>
    (x=t child ∧ (if binder then R nextWidth (t om) ∧ (∀ a,R a nextWidth ↔ R a (t width) ∨ a=t width)
      else nextWidth=t width)) ∧
    ∃ next,RawRunValue R (t graph) (t key) next ∧ ModelsSetPair R (t out) (t tag) next) ?_).trans ?_
  · intro s x r nextWidth
    simp only [DeltaFormula.realize,realize_rawUpperUnaryWidthF,Fin.snoc_castSucc,Fin.snoc_last]
    refine and_congr_right' ((realize_bindRunValueF R _ _ _ _
      (fun y=>ModelsSetPair R (t out) (t tag) y) ?_).trans ?_)
    · intros
      simp only [realize_actualPair,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
    · simp only [Fin.snoc_castSucc]
  · constructor
    · rintro ⟨x,w,hKey,⟨rfl,hWidth⟩,y,hRead,hOut⟩
      exact ⟨w,y,hKey,hWidth,hRead,hOut⟩
    · rintro ⟨w,y,hKey,hWidth,hRead,hOut⟩
      exact ⟨t child,w,hKey,⟨rfl,hWidth⟩,y,hRead,hOut⟩

def rawUpperUnaryKeyStepF {n : ℕ} (binder : Bool)
    (om tag root width domain graph out key : Fin n) : DeltaFormula n :=
  (singletonSet domain key).and
    (bindActualPair root (fun a tag' child=>
      (DeltaFormula.equal tag' (a tag)).and
        (rawUpperUnaryChildF binder (a om) (a tag) child (a width) (a graph) (a out) (a key))))

theorem realize_rawUpperUnaryKeyStepF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (binder : Bool) (om tag root width domain graph out key : Fin n) (t : Fin n→D) :
    (rawUpperUnaryKeyStepF binder om tag root width domain graph out key).realize R t ↔
      RawUpperUnaryKeyStep R binder (t om) (t tag) (t root) (t width) (t domain) (t graph) (t out) (t key) := by
  unfold rawUpperUnaryKeyStepF RawUpperUnaryKeyStep
  simp only [DeltaFormula.realize,realize_singletonSet]
  refine (and_congr_right' (realize_bindActualPair_of_exactRead R _ _ _ (fun tag' child=>
    tag'=t tag ∧ ∃ nextWidth next,ModelsSetPair R (t key) child nextWidth ∧
    (if binder then R nextWidth (t om) ∧ (∀ a,R a nextWidth ↔ R a (t width) ∨ a=t width)
      else nextWidth=t width) ∧ RawRunValue R (t graph) (t key) next ∧ ModelsSetPair R (t out) (t tag) next) ?_)).trans ?_
  · intros
    simp only [DeltaFormula.realize,realize_rawUpperUnaryChildF,Fin.snoc_castSucc,Fin.snoc_last]
  · constructor
    · rintro ⟨hD,tag',child,hSrc,rfl,w,y,hK,hW,hRun,hOut⟩
      exact ⟨child,w,y,hSrc,hK,hD,hW,hRun,hOut⟩
    · rintro ⟨child,w,y,hSrc,hK,hD,hW,hRun,hOut⟩
      exact ⟨hD,t tag,child,hSrc,rfl,w,y,hK,hW,hRun,hOut⟩

def rawUpperConjunctionKeyStepF {n : ℕ} (tag root width domain graph out image : Fin n) : DeltaFormula n :=
  (bindActualPair root (fun a tag' roster=>
    (DeltaFormula.equal tag' (a tag)).and (rawSameAssignmentKeyBankF roster (a width) (a domain)))).and
      ((rawRunImage graph image).and (actualPair out tag image))

theorem realize_rawUpperConjunctionKeyStepF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (tag root width domain graph out image : Fin n) (t : Fin n→D) :
    (rawUpperConjunctionKeyStepF tag root width domain graph out image).realize R t ↔
      RawUpperConjunctionKeyStep R (t tag) (t root) (t width) (t domain) (t graph) (t out) (t image) := by
  unfold rawUpperConjunctionKeyStepF RawUpperConjunctionKeyStep
  simp only [DeltaFormula.realize,realize_rawRunImage,realize_actualPair]
  refine (and_congr_left' (realize_bindActualPair_of_exactRead R _ _ _ (fun tag' roster=>
    tag'=t tag ∧ RawSameAssignmentKeyBank R roster (t width) (t domain)) ?_)).trans ?_
  · intros
    simp only [DeltaFormula.realize,realize_rawSameAssignmentKeyBankF,Fin.snoc_last,Fin.snoc_castSucc]
  · constructor
    · rintro ⟨⟨label,roster,hP,rfl,hKeys⟩,hImg,hOut⟩
      exact ⟨roster,hP,hKeys,hImg,hOut⟩
    · rintro ⟨roster,hP,hKeys,hImg,hOut⟩
      exact ⟨⟨t tag,roster,hP,rfl,hKeys⟩,hImg,hOut⟩

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawUpperUnaryKeyStepF
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawUpperConjunctionKeyStepF
