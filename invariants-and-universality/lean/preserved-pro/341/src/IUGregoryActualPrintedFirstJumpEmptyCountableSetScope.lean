import IUGregoryPrintedFirstJumpConditionalThreeArms
import IUGregoryFragmentRecords

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open scoped Classical
universe gregoryEmptySetCodeX

/-- One explicit optional enumeration code, so the printed
countable-set clause may include the empty set. Its measurable
space is just Bool times the original sequence code. -/
def printedOptionalCountableRange (x : Bool×ValueList) : Set Cantor :=
  if x.1 then Set.range x.2 else ∅

/-- The finite/empty convention in ar:arrow (3) does not
strengthen or weaken the actual antichain statement: once the
empty range occurs its inclusion in all others forces exactly one
target class, and otherwise the old sequence code reads it all. -/
theorem printedFirstJump_antichain_iff_allowing_empty_range
    {X : Type gregoryEmptySetCodeX} [MeasurableSpace X] (F : Setoid X) :
    PrintedFirstJumpInclusionAntichain F ↔
      ∃ f : X→Bool×ValueList,Measurable f ∧
        (∀ x y,F.r x y↔printedOptionalCountableRange (f x)=printedOptionalCountableRange (f y)) ∧
        (∀ x y,printedOptionalCountableRange (f x)⊆printedOptionalCountableRange (f y)→F.r x y) := by
  constructor
  · rintro ⟨f,mf,e,anti⟩
    refine ⟨fun x=>(true,f x),measurable_const.prodMk mf,?_,?_⟩
    · intro x y
      simpa [printedOptionalCountableRange] using e x y
    · intro x y inc
      apply anti x y
      simpa [printedOptionalCountableRange] using inc
  · rintro ⟨f,mf,e,anti⟩
    by_cases h : ∃ x,(f x).1=false
    · obtain ⟨x,hx⟩ := h
      have q (y : X) : F.r x y := by
        apply anti x y
        have empty : printedOptionalCountableRange (f x)=∅ := by simp [printedOptionalCountableRange,hx]
        rw [empty]
        exact Set.empty_subset _
      have all (a b : X) : F.r a b := F.trans (F.symm (q a)) (q b)
      let one : ValueList := fun _ _=>false
      exact ⟨fun _=>one,measurable_const,fun a b=>⟨fun _=>rfl,fun _=>all a b⟩,
        fun a b _=>all a b⟩
    · have live (x : X) : (f x).1=true := by
        cases hBit : (f x).1 with
        | false => exact False.elim (h ⟨x,hBit⟩)
        | true => rfl
      refine ⟨fun x=>(f x).2,measurable_snd.comp mf,?_,?_⟩
      · intro x y
        simpa [printedOptionalCountableRange,live x,live y] using e x y
      · intro x y inc
        apply anti x y
        simpa [printedOptionalCountableRange,live x,live y] using inc

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.printedFirstJump_antichain_iff_allowing_empty_range
