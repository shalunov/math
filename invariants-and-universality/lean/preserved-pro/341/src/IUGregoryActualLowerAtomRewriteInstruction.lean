import IUGregoryActualBoundedRunChart
import IUGregoryActualAtomicFixedLowerShift
import IUGregoryActualNumeralBind

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

/-- Read an ordered pair into two actual trailing assignment slots.
This reusable form avoids repeating any numeric binder arithmetic
across node-specific proof branches. -/
def bindPairSnocF {n : ℕ} (pairAt : Fin n) (q : DeltaFormula (n+2)) : DeltaFormula n :=
  bindActualPair pairAt (fun up a b=>q.relabelSlots (Fin.snoc (Fin.snoc up a) b))

theorem realize_bindPairSnocF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (pairAt : Fin n) (q : DeltaFormula (n+2)) (t : Fin n→D) :
    (bindPairSnocF pairAt q).realize R t ↔
      ∃ a b,ModelsSetPair R (t pairAt) a b ∧ q.realize R (Fin.snoc (Fin.snoc t a) b) := by
  unfold bindPairSnocF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro sg a sr b
  rw [realize_relabelSlots]
  have e : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t sg) a) sr) b) ∘
      Fin.snoc (Fin.snoc (fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (n+1)).castSucc.castSucc) (Fin.last (n+3)) =
      Fin.snoc (Fin.snoc t a) b := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_ ) i
    · simp [Function.comp_apply]
    · refine Fin.lastCases ?_ (fun j=>?_ ) j
      · simp [Function.comp_apply]
      · simp [Function.comp_apply]
  rw [e]

def skipFirstPairSlots {n : ℕ} : Fin (n+2)→Fin (n+4) :=
  Fin.snoc (Fin.snoc (fun i : Fin n=>i.castSucc.castSucc.castSucc.castSucc)
    (Fin.last (n+2)).castSucc) (Fin.last (n+3))

theorem snoc_skipFirstPairSlots {D : Type u} {n : ℕ}
    (t : Fin n→D) (tag rest sym data : D) :
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t tag) rest) sym) data ∘ skipFirstPairSlots =
      Fin.snoc (Fin.snoc t sym) data := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_ ) i
  · simp [skipFirstPairSlots,Function.comp_apply]
  · refine Fin.lastCases ?_ (fun j=>?_ ) j
    · simp [skipFirstPairSlots,Function.comp_apply]
    · simp [skipFirstPairSlots,Function.comp_apply]

/-- Expose the physical relation label and immutable argument
payload of an actual atom. The argument payload is not decoded or
copied as a guessed external list. -/
def bindAtomFrontF {n : ℕ} (atom root : Fin n) (q : DeltaFormula (n+2)) : DeltaFormula n :=
  bindPairSnocF root
    ((DeltaFormula.equal (Fin.last n).castSucc atom.castSucc.castSucc).and
      (bindPairSnocF (Fin.last (n+1)) (q.relabelSlots skipFirstPairSlots)))

theorem realize_bindAtomFrontF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (atom root : Fin n) (q : DeltaFormula (n+2)) (t : Fin n→D) :
    (bindAtomFrontF atom root q).realize R t ↔
      ∃ front label data,ModelsSetPair R (t root) (t atom) front ∧
        ModelsSetPair R front label data ∧ q.realize R (Fin.snoc (Fin.snoc t label) data) := by
  simp only [bindAtomFrontF,realize_bindPairSnocF,realize_relabelSlots,DeltaFormula.realize,
    Fin.snoc_last,Fin.snoc_castSucc,snoc_skipFirstPairSlots]
  constructor
  · rintro ⟨tag,front,hP,rfl,label,data,hD,hq⟩
    exact ⟨front,label,data,hP,hD,hq⟩
  · rintro ⟨front,label,data,hP,hD,hq⟩
    exact ⟨t atom,front,hP,rfl,label,data,hD,hq⟩

/-- The local atomic instruction of the fixed-five program.
Only the relation numeral moves. The input/output have exactly
the same actual arity/argument payload, and there are no
dependencies at all. Slots are omega, atom, old, children, new. -/
def fixedLowerAtomRewriteF {n : ℕ} (omega atom old children out : Fin n) : DeltaFormula n :=
  ((bAll children (fun _ z=>(DeltaFormula.equal z z).neg)).and
    (bindAtomFrontF atom old
      (bindAtomFrontF atom.castSucc.castSucc out.castSucc.castSucc
        ((DeltaFormula.equal (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+3))).and
          (fixedLowerSymbolF.relabelSlots
            ![omega.castSucc.castSucc.castSucc.castSucc,
              atom.castSucc.castSucc.castSucc.castSucc,
              (Fin.last n).castSucc.castSucc.castSucc,
              (Fin.last (n+2)).castSucc])))))

theorem realize_fixedLowerAtomRewriteF {D : Type u} (R : D→D→Prop) {n : ℕ}
    (omega atom old children out : Fin n) (t : Fin n→D) :
    (fixedLowerAtomRewriteF omega atom old children out).realize R t ↔
      (∀ z,¬R z (t children)) ∧
        ∃ oldFront oldLabel newFront newLabel data,
          ModelsSetPair R (t old) (t atom) oldFront ∧
          ModelsSetPair R oldFront oldLabel data ∧
          ModelsSetPair R (t out) (t atom) newFront ∧
          ModelsSetPair R newFront newLabel data ∧
          fixedLowerSymbolF.realize R ![t omega,t atom,oldLabel,newLabel] := by
  simp only [fixedLowerAtomRewriteF,realize_bAll,realize_bindAtomFrontF,realize_relabelSlots,
    DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last]
  have assignment (label data newLabel newData : D) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t label) data) newLabel) newData ∘
        ![omega.castSucc.castSucc.castSucc.castSucc,atom.castSucc.castSucc.castSucc.castSucc,
          (Fin.last n).castSucc.castSucc.castSucc,(Fin.last (n+2)).castSucc] =
        ![t omega,t atom,label,newLabel] := by
    funext i
    fin_cases i <;> simp [Function.comp_apply]
  simp only [assignment]
  constructor
  · rintro ⟨empty,oldFront,oldLabel,data,hOld,ho,newFront,newLabel,newData,hNew,hn,hEq,hShift⟩
    have noMem (z : D) (hz : R z (t children)) : False := (empty z hz) True.intro
    exact ⟨noMem,oldFront,oldLabel,newFront,newLabel,data,hOld,ho,hNew,hEq.symm ▸ hn,hShift⟩
  · rintro ⟨empty,oldFront,oldLabel,newFront,newLabel,data,hOld,ho,hNew,hn,hShift⟩
    exact ⟨fun z hz _=>(empty z hz),oldFront,oldLabel,data,hOld,ho,newFront,newLabel,data,
      hNew,hn,rfl,hShift⟩

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_bindAtomFrontF
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_fixedLowerAtomRewriteF
