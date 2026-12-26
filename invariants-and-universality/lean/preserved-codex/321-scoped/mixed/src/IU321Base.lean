import IURowPermutation211
import LNEnumerate
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Logic.Equiv.Option

/-! The ordinary ZFC reading of §3.2.1. Every original input is presented by
an array of padded enumerations. No measurable structure is used on the
quotient of enumerations or on the common answer type. -/

open Set Function InvariantsUniversality.RowPermutation

namespace IU321

abbrev Xh := {s : Set C // s.Countable}
abbrev X := {s : Set C // s.Countable ∧ s.Infinite}
abbrev ENum := ℕ → Option C

/-- A blank is an isolated extra point. -/
scoped instance paddedSpace : MeasurableSpace (Option C) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0} C) inferInstance

def denote (a : ENum) : Xh :=
  ⟨{r | ∃ j, a j = some r}, (countable_range a).preimage (f := some) (fun _ _ h => Option.some.inj h)⟩

def Presents {m : ℕ} (a : Fin m → ENum) (s : Fin m ↪ X) : Prop :=
  ∀ i, (denote (a i)).1 = (s i).1

def Valid (m : ℕ) : Set (Fin m → ENum) := {a | ∃ s, Presents a s}

def BorelLift (e : Xh ↪ X) : Prop :=
  ∃ L : ENum → ENum, Measurable L ∧ ∀ a, (denote (L a)).1 = (e (denote a)).1

end IU321
