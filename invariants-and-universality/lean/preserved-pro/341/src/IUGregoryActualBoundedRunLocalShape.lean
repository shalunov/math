import IUGregoryActualCollectedRunChart

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- Accessibility need only bound the keys that a real local
child shape consults. In particular, the ambient accessible
relation may forget a tuple or a witness register while the
actual local child object still records its exact required values. -/
theorem actual_bounded_run_exists_of_local_child_shape {D : Type u}
    (R : D→D→Prop) (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (union : HasInternalUnion R) (insert : HasInternalInsert R)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b)
    (q : DeltaFormula 6) (par : D) (down : D→D→Prop) (good : D→Prop)
    (childShape : D→D→Prop)
    (children : ∀ x,Acc down x→good x→∃ c,childShape x c)
    (smaller : ∀ x c z,good x→childShape x c→R z c→down z x ∧ good z)
    (localStep : ∀ x,Acc down x→good x→∀ c,childShape x c→
      ∀ bank rows dep,RawRunChart R q par bank rows→
        RawRunGraphOn R c dep→(∀ i,R i dep→R i rows)→
          ∃ y w,q.realize R ![par,x,c,dep,y,w])
    {x : D} (acc : Acc down x) (goodX : good x) :
    ∃ y packet bank rows,ModelsSetPair R packet bank rows ∧
      RawRunChart R q par bank rows ∧ RawRunValue R rows x y := by
  revert goodX
  induction acc with
  | intro x childAcc ih =>
    intro gx
    have ac : Acc down x := .intro x childAcc
    obtain ⟨c,hC⟩ := children x ac gx
    have ready (z : D) (hz : R z c) :
        ∃ y cert bank rows,ModelsSetPair R cert bank rows ∧
          RawRunChart R q par bank rows ∧ RawRunValue R rows z y := by
      obtain ⟨zl,zg⟩ := smaller x c z gx hC hz
      exact ih z zl zg
    obtain ⟨bank,rows,dep,hChart,hGraph,hSubset⟩ :=
      actual_collect_child_run_chart R coll sep union q par c ready pair
    obtain ⟨y,w,hQ⟩ := localStep x ac gx c hC bank rows dep hChart hGraph hSubset
    obtain ⟨packet,b,g,hP,hG,hV⟩ :=
      actual_append_run_parent R insert pair q par x y bank rows c dep w hChart hGraph hSubset hQ
    exact ⟨y,packet,b,g,hP,hG,hV⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_bounded_run_exists_of_local_child_shape
