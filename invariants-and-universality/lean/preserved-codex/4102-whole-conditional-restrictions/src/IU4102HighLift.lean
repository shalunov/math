import IU4102RawPrefixSplice
import IU4102JointSlides
import IU4102TreeObservers
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p l U D T Y Y' : V}

/-- Retain all rows below the cut and use the second diagram from the cut on. -/
theorem PhysicalChart.highSplice (H : ZF V) (ha : ord a)
    (chart : PhysicalChart w a I z o N X p)
    (la : le l a) (dx : D ∈ X) (tx : T ∈ X) :
    ∃ D', D' ∈ X ∧ RawBelow D D' l ∧ RawAfter a T D' l := by
  obtain ⟨D',raw,read⟩ := actualRawPrefixSplice (u := l) H
    ((chart.space D).mp dx) ((chart.space T).mp tx)
  exact ⟨D',(chart.space D').mpr raw,
    fun i il f => (rawSplicePrefix read i (subOfLe ha la i il) il f).symm,
    fun i ia il f => (rawSpliceTail read i ia il f).symm⟩

/-- A single open map implements the original action on every new tail.
The prefix is supplied by the fixed action on the original diagrams. -/
theorem DiagramMove.highLift (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mv : DiagramMove w a L W U D Y)
    (la : le l a) (low : RawBelow Y Y' l) (yx : Y' ∈ X) :
    ∃ f, OpenParam w f ∧ ∀ x y Z T D', val f x y → val p x Z → val p y T →
      D' ∈ X → RawBelow D D' l → RawAfter a Z D' l →
      ∃ T', T' ∈ X ∧ RawBelow Y' T' l ∧ RawAfter a T T' l ∧ Reindexed w a L W D' T' := by
  obtain ⟨f,lift'⟩ := liftGraph H num bank mv.per trees
  refine ⟨f,lift'.isOpen H num bank mv.per trees,?_⟩
  intro x y Z T D' xy xz yt dx hd sd
  have act := ((lift'.read x y).mp xy).2.diagram H num bank trees mv.per chart xz yt
  obtain ⟨T',tx,ht,st⟩ := chart.highSplice H trees.height la yx (typed chart.fn yt).2
  exact ⟨T',tx,ht,st,U,mv.splice act ((chart.space D').mp dx) ((chart.space T').mp tx)
    hd (fun i il g => (low i il g).trans (ht i il g)) sd st⟩

#print axioms PhysicalChart.highSplice
#print axioms DiagramMove.highLift

end IU4102.Native
