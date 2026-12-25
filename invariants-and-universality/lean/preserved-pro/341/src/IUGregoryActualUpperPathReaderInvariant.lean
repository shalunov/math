import IUGregoryActualUpperPathBoundedStep
import IUGregoryFiniteVocabularyFormulaReader

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def RawUpperPathZero {D : Type u} (R : D→D→Prop) (om z o state : D) : Prop :=
  ∃ root row width slot,ModelsSetPair R state root row ∧ ModelsSetPair R row width slot ∧
    R width om ∧ R slot width ∧ ∃ graph,RawAtomFrame R root z o o graph ∧
      RawLiteralFiniteGraph R [(z,slot)] graph

def RawUpperPathWitness {D : Type u} (R : D→D→Prop) (tuple : Bool)
    (om z o input length root width slot witness : D) : Prop :=
  ∃ start rest finish run,ModelsSetPair R witness start rest ∧ ModelsSetPair R rest finish run ∧
    RawUpperPathZero R om z o start ∧ RawValuationKey R finish root width slot ∧
    RawNumeralIteration R (DeltaFormula.rawUpperPathStepF tuple) om input z start length finish run

namespace DeltaFormula

def rawUpperPathZeroF {n : ℕ} (om z o state : Fin n) : DeltaFormula n :=
  bindRawValuationKeyF state (fun a root _ width slot=>
    (DeltaFormula.mem width (a om)).and
      ((DeltaFormula.mem slot width).and
        (rawLiteralFiniteAtomF (a z) root (a o) (a o) [(a z,slot)])))

theorem realize_rawUpperPathZeroF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (om z o state : Fin n) (t : Fin n→D) :
    (rawUpperPathZeroF om z o state).realize R t ↔ RawUpperPathZero R (t om) (t z) (t o) (t state) := by
  unfold rawUpperPathZeroF RawUpperPathZero
  refine realize_bindRawValuationKeyF R _ _ _ (fun root _ width slot=>
    R width (t om) ∧ R slot width ∧ ∃ graph,RawAtomFrame R root (t z) (t o) (t o) graph ∧
      RawLiteralFiniteGraph R [(t z,slot)] graph) ?_
  intros
  simp only [DeltaFormula.realize,realize_rawLiteralFiniteAtomF,Fin.snoc_castSucc,Fin.snoc_last,
    List.map_cons,List.map_nil]

def rawUpperPathWitnessF {n : ℕ} (tuple : Bool)
    (om z o input length root width slot witness : Fin n) : DeltaFormula n :=
  bindActualPair witness (fun a start rest=>
    (rawUpperPathZeroF (a om) (a z) (a o) start).and
      (bindActualPair rest (fun b finish run=>
        (rawValuationKeyF finish ((b ∘ a) root) ((b ∘ a) width) ((b ∘ a) slot)).and
          (rawNumeralIterationF (rawUpperPathStepF tuple) ((b ∘ a) om) ((b ∘ a) input) ((b ∘ a) z)
            (b start) ((b ∘ a) length) finish run))))

theorem realize_rawUpperPathWitnessF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (tuple : Bool) (om z o input length root width slot witness : Fin n) (t : Fin n→D) :
    (rawUpperPathWitnessF tuple om z o input length root width slot witness).realize R t ↔
      RawUpperPathWitness R tuple (t om) (t z) (t o) (t input) (t length) (t root) (t width) (t slot) (t witness) := by
  unfold rawUpperPathWitnessF RawUpperPathWitness
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun start rest=>
    RawUpperPathZero R (t om) (t z) (t o) start ∧ ∃ finish run,ModelsSetPair R rest finish run ∧
      RawValuationKey R finish (t root) (t width) (t slot) ∧
      RawNumeralIteration R (rawUpperPathStepF tuple) (t om) (t input) (t z) start (t length) finish run) ?_).trans ?_
  · intro s start r rest
    simp only [DeltaFormula.realize,realize_rawUpperPathZeroF,Fin.snoc_last,Fin.snoc_castSucc]
    refine and_congr_right' ((realize_bindActualPair_of_exactRead R _ _ _ (fun finish run=>RawValuationKey R finish (t root) (t width) (t slot) ∧ RawNumeralIteration R (rawUpperPathStepF tuple) (t om) (t input) (t z) start (t length) finish run) ?_).trans ?_)
    · intros
      simp only [DeltaFormula.realize,realize_rawValuationKeyF,realize_rawNumeralIterationF,
        Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
    · simp only [Fin.snoc_last]
  · constructor
    · rintro ⟨start,rest,hP,hZero,finish,run,hRest,hEnd,hRun⟩
      exact ⟨start,rest,finish,run,hP,hRest,hZero,hEnd,hRun⟩
    · rintro ⟨start,rest,finish,run,hP,hRest,hZero,hEnd,hRun⟩
      exact ⟨start,rest,hP,hZero,finish,run,hRest,hEnd,hRun⟩

end DeltaFormula

def upperPathFormula (tuple : Bool) (j : ℕ) {width : ℕ}
    (inputs : Fin j→Fin width) (slot : Fin width) : Formula width :=
  if tuple then Formula.codeTupleAt j inputs slot else Formula.codeNumberAt j slot

def UpperPathInput {D : Type u} (R : D→D→Prop) (digits : ℕ→D) (graph : D) (tuple : Bool)
    {j width : ℕ} (inputs : Fin j→Fin width) : Prop :=
  tuple=true→∀ i : Fin j,RawRunValue R graph (digits i) (digits (inputs i))

/-- Our physical path invariant uses actual width and target slot
as part of the key. The old reader is free to accept every exact
tuple-prefix read at that width, not one external assignment. -/
def ActualUpperPathState {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ) (B : RawBank)
    (graph : ℕ) (tuple : Bool) (j key : ℕ) : Prop :=
  ∃ (w root : ℕ) (slot : Fin w),RawValuationKey (rawMem E) key root (nums w) (nums slot) ∧
    ∀ inputs : Fin j→Fin w,UpperPathInput (rawMem E) nums graph tuple inputs →
      ∃ recv : ActualMarkedFormulaRead.{u} (E:=E) nums B (upperPathFormula tuple j inputs slot),
        recv.root=root

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawUpperPathWitnessF
