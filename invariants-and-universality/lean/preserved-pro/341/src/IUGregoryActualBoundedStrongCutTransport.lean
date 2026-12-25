import IUGregoryActualDeltaRelabelSlotsStock
import IUGregoryNativeRawPairAndRunValueStock
import IUGregoryNativeRawCollectionStock
import IUGregoryWFRankCollection
import IUGregoryActualOriginalIndexedTheoryData
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

/-- Project the first new coordinate of the bounded witness
formula, but only over the actual source object. Parameters and
the second coordinate are read at their unchanged slots. -/
def boundedWitnessForSomeMember {n : ℕ} (q : DeltaFormula (n+2)) : DeltaFormula (n+2) :=
  let par : Fin n→Fin (n+2) := Fin.castSucc ∘ Fin.castSucc
  let src := Fin.castSucc (Fin.last n)
  let val := Fin.last (n+1)
  bExists src (fun up x=>q.relabelSlots (Fin.append (up∘par) ![x,up val]))

theorem realize_boundedWitnessForSomeMember {D : Type u} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula (n+2)) (params : Fin n→D) (src value : D) :
    q.boundedWitnessForSomeMember.realize R (Fin.snoc (Fin.snoc params src) value) ↔
      ∃ x, R x src ∧ q.realize R (Fin.append params ![x,value]) := by
  let env : Fin (n+2) → D := Fin.snoc (Fin.snoc params src) value
  let par : Fin n→Fin (n+2) := Fin.castSucc ∘ Fin.castSucc
  let val := Fin.last (n+1)
  let slots (x : Fin (n+3)) : Fin (n+2)→Fin (n+3) :=
    Fin.append (Fin.castSucc∘par) ![x,Fin.castSucc val]
  have assignment (x : D) :
      (Fin.snoc env x : Fin (n+3) → D) ∘ slots (Fin.last (n+2)) = Fin.append params ![x,value] := by
    funext j
    refine Fin.addCases (fun k=>?_ ) (fun k=>?_ ) j
    · simp only [slots,Function.comp_apply,Fin.append_left,par,env,Fin.snoc_castSucc]
    · fin_cases k <;> simp [slots,env,val,Function.comp_apply,Fin.append_right]
  change (boundedWitnessForSomeMember q).realize R env ↔ _
  rw [boundedWitnessForSomeMember,realize_bExists]
  change (∃ x, R x (env (Fin.castSucc (Fin.last n))) ∧
    (q.relabelSlots (slots (Fin.last (n+2)))).realize R (Fin.snoc env x)) ↔ _
  have srcRead : env (Fin.castSucc (Fin.last n))=src := by simp [env]
  rw [srcRead]
  apply exists_congr
  intro x
  rw [realize_relabelSlots,assignment x]

end DeltaFormula

/-- Exact strong bounded collection follows from the verified local
bounded collection and separation axioms: first collect witnesses,
then remove precisely the rows that fail to serve an actual member
of the one original source object. -/
theorem collects_strongly_bounded_tuple_of_collection_and_separation
    {D : Type u} (R : D→D→Prop)
    (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (n : ℕ) (q : DeltaFormula (n+2)) (params : Fin n→D) :
    CollectsStrongly R (fun x y=>q.realize R (Fin.append params ![x,y])) := by
  intro src hb
  obtain ⟨pool,hPool⟩ := coll n q params src hb
  obtain ⟨kept,hKept⟩ := sep (n+1) q.boundedWitnessForSomeMember (Fin.snoc params src) pool
  refine ⟨kept,?_ ,?_⟩
  · intro x hx
    obtain ⟨y,hy,hq⟩ := hPool x hx
    apply Exists.intro y
    refine ⟨(hKept y).mpr ⟨hy,?_⟩,hq⟩
    exact (DeltaFormula.realize_boundedWitnessForSomeMember R q params src y).mpr ⟨x,hx,hq⟩
  · intro y hy
    exact (DeltaFormula.realize_boundedWitnessForSomeMember R q params src y).mp
      ((hKept y).mp hy).2

/-- A collection of actual witness-pairs gives a single common
preimage cut. Coverage and the absence of extraneous rows are
proved for the same raw object, before any selected index or
external tuple appears. -/
theorem actual_tagged_common_preimage_cut
    {D : Type u} (R : D→D→Prop)
    (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (n : ℕ) (q : DeltaFormula (n+2)) (params : Fin n→D)
    (src J : D) (types : D→Set D)
    (coverage : ∀ x, R x src → ∃ y,q.realize R (Fin.append params ![x,y]))
    (oldRow : ∀ x y, R x src → q.realize R (Fin.append params ![x,y]) →
      ∃ i p,R i J ∧ p ∈ types i ∧ ModelsSetPair R y i p) :
    ∃ cut,RawTaggedTypeCut R J types cut ∧
      ∀ x,R x src→∃ y,R y cut ∧ q.realize R (Fin.append params ![x,y]) := by
  obtain ⟨cut,hCov,hUsed⟩ :=
    collects_strongly_bounded_tuple_of_collection_and_separation R coll sep n q params src coverage
  refine ⟨cut,?_ ,hCov⟩
  intro y hy
  obtain ⟨x,hx,h⟩ := hUsed y hy
  exact oldRow x y hx h

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_boundedWitnessForSomeMember
#print axioms InvariantsUniversality.GregoryFragment.collects_strongly_bounded_tuple_of_collection_and_separation
#print axioms InvariantsUniversality.GregoryFragment.actual_tagged_common_preimage_cut
