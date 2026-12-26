import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Bitwise

/-! The fixed first condition of §13.B.1 is included in every assignment. -/
namespace IU13B

abbrev C := ℕ → Bool
abbrev Term (n : ℕ) := ContinuousMap C (Fin (2 ^ n))
abbrev Stream := (n : ℕ) → Term n

def bits {n : ℕ} (v : Fin (2 ^ n)) (i : ℕ) : Bool := v.val.testBit i

def E (x : C) : Prop := ∃ n : ℕ, ∃ d : Bool, ∀ k ≥ n, x k = d

structure Assignment where
  val : C → Option C
  small : {x | val x ≠ none}.Countable
  fixed : ∀ x, E x → val x = some (fun _ => false)

def Assignment.Ext (a b : Assignment) : Prop :=
  ∀ x y, b.val x = some y → a.val x = some y

end IU13B
