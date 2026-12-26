import HostCategory
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace IU17101

/-- A bounded finite-dimensional representation. Taking the operator norm on the
endomorphisms of a finite-dimensional orthogonal representation gives this form. -/
structure Representation (G : MG) where
  E : Type
  [ring : NormedRing E]
  [alg : NormedAlgebra ℝ E]
  [fin : FiniteDimensional ℝ E]
  map : G →* E
  cont : Continuous map
  norm_le : ∀ x, ‖map x‖ ≤ 1

attribute [instance] Representation.ring Representation.alg Representation.fin

def Linear (Q : MG) : Prop := ∃ p : Representation Q, Function.Injective p.map

def SeparatesPoints : Prop :=
  ∀ G : MG, CompactSpace G → ∀ x : G, x ≠ 1 → ∃ p : Representation G, p.map x ≠ 1

end IU17101
