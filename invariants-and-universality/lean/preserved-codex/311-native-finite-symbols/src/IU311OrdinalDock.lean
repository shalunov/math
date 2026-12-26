import IU311OrdinalReadout
import IU321Interface

open Set Function
open IU311FiniteSymbols IU311OrdinalReadout

namespace IU311OrdinalDock

theorem shared_shape {n : ℕ} (s : Fin n → IU321.Xh) :
    IU321.shape s = IU311OrdinalReadout.shape s := by
  rfl

/-- The actual ordinary countable ZFC ordinal conclusion of §3.1.1
discharges the literal published §3.2.1 ordinal-copy premise; it
is not the separate internal AD interface. -/
theorem ordinalCopy : IU321.OrdinalCopy.{0,0} := by
  intro J c n g hg
  let eRange (j : J) : range (g j) ↪ ℕ := by
    let cnt : Countable (range (g j)) := (hg j).1
    letI : Encodable (range (g j)) := Encodable.ofCountable _
    exact ⟨Encodable.encode,Encodable.encode_injective⟩
  let color (j : J) (t : Tuple (n j)) := eRange j ⟨g j t,mem_range_self t⟩
  have hr (j : J) : readable (color j) := by
    refine ⟨to_countable _,?_⟩
    intro i
    by_cases h : ∃ o : range (g j), eRange j o = i
    · obtain ⟨o,ho⟩ := h
      have eq : fiberRead (color j) i = {a | ∃ t, IU321.Presents a t ∧ g j t = o.val} := by
        ext a
        constructor
        · rintro ⟨t,hp,ht⟩
          exact ⟨t,hp,congrArg Subtype.val ((eRange j).injective (ht.trans ho.symm))⟩
        · rintro ⟨t,hp,ht⟩
          exact ⟨t,hp,(congrArg (eRange j) (Subtype.ext ht)).trans ho⟩
      rw [eq]
      exact (hg j).2 o.val
    · have eq : fiberRead (color j) i = ∅ := by
        ext a
        constructor
        · rintro ⟨t,_,ht⟩
          exact (h ⟨⟨g j t,mem_range_self t⟩,ht⟩).elim
        · exact False.elim
      rw [eq]
      exact MeasurableSet.empty
  obtain ⟨e,lift,meets,ordinal⟩ := simultaneous_ordinary_ordinal_tests
    n (fun _ => ℕ) (fun _ => 0) color hr
  refine ⟨e,lift,?_,?_⟩
  · intro m s
    exact meets m s
  · intro j s t hs
    exact congrArg Subtype.val ((eRange j).injective (ordinal j s t hs))

end IU311OrdinalDock

#print axioms IU311OrdinalDock.shared_shape
#print axioms IU311OrdinalDock.ordinalCopy
