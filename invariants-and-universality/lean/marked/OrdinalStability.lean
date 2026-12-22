module

public import CountableLimit
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

open Set Order Function Cardinal Ordinal MeasureTheory
open scoped Ordinal

namespace InvariantsUniversality.HKLOrdinal

open HKLColoring HKLTerminal HKLSuccessor

/-- The actual countable ordinals in the stock ordinal type. -/
abbrev Stage := Iio (ω₁ : Ordinal.{0})

def start : Stage := ⟨0, (isSuccLimit_omega (1 : Ordinal)).pos⟩

def advance (a : Stage) : Stage :=
  ⟨Order.succ a.val, (isSuccLimit_omega (1 : Ordinal)).succ_lt a.property⟩

theorem lt_advance (a : Stage) : a < advance a := lt_succ a.val

theorem advance_injective : Injective advance :=
  fun _ _ h => Subtype.ext (Order.succ_injective (congrArg Subtype.val h))

theorem le_of_lt_advance {a b : Stage} (h : a < advance b) : a ≤ b :=
  show a.val ≤ b.val from Order.le_of_lt_succ (show a.val < Order.succ b.val from h)

theorem start_lt_of_ne {a : Stage} (h : a ≠ start) : start < a := by
  exact (show (0 : Ordinal) ≤ a.val from zero_le).lt_of_ne
    (fun hab => h (Subtype.ext hab.symm))

instance countableBelow (a : Stage) : Countable (Iio a) := by
  let : Countable (Iio a.val) := countable_Iio_of_lt_omega_one a.property
  let f (b : Iio a) : Iio a.val := ⟨b.val.val,b.property⟩
  exact (show Injective f from fun b c h => Subtype.ext (Subtype.ext (congrArg (fun t : Iio a.val => t.val) h))).countable

/-- Every increasing family of sets of countable labels stabilizes.
It is the set of labels that stabilizes, NOT the sets/state defining a label.
The bound is the supremum of a hitting ordinal for each label that ever
appears below omega one. -/
theorem countable_label_stabilization {I : Type*} [Countable I]
    (T : Stage → Set I) (hT : Monotone T) :
    ∃ a : Stage, ∀ b ≥ a, T b = ⋃ c, T c := by
  classical
  let hit (i : I) : Stage := if h : ∃ a, i ∈ T a then Classical.choose h else start
  have hhit (i : I) (h : ∃ a, i ∈ T a) : i ∈ T (hit i) := by
    simpa only [hit, dite_eq_left h] using Classical.choose_spec h
  let a : Stage := ⟨⨆ i, (hit i).val, Ordinal.iSup_lt_omega_one fun i => (hit i).property⟩
  have hle (i : I) : hit i ≤ a := by
    exact Ordinal.le_iSup (fun i => (hit i).val) i
  refine ⟨a,fun b hb => Set.Subset.antisymm ?_ ?_⟩
  · exact subset_iUnion T b
  · intro i hi
    exact hT ((hle i).trans hb) (hhit i (mem_iUnion.mp hi))

end InvariantsUniversality.HKLOrdinal
end
