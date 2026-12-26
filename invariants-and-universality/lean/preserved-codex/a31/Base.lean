import Minor
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases

open SimpleGraph

namespace CofiniteChain

abbrev triangle : SimpleGraph (Fin 3) := ⊤

def claw : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Countably many separate copies of the path with n+1 vertices. -/
def U (n : ℕ) : SimpleGraph (ℕ × Fin (n+1)) where
  Adj x y := x.1 = y.1 ∧ (pathGraph (n+1)).Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

end CofiniteChain
