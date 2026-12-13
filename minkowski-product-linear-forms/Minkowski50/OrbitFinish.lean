module

public import Minkowski50.FlagOrbit
public import Minkowski50.BaseOne

@[expose] public section

namespace Inhomogeneous
open Cert

def CompactInput : Prop := ∀ d, 1 < d → d ≤ 50 → Attains stableCases d
def StepInput : Prop :=
  ∀ d, 1 < d → d ≤ 50 → (∀ i, 0 < i → i < d → Basic stableCases i) →
    ∀ a c m e, stableCases d c m e → a ≤ c → Optimal stableCases d a m →
      Split stableCases d c m e ∨ Interior stableCases d c m

theorem product50_of_geometric_step (hc : CompactInput) (hs : StepInput) :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  product50_of_two_inputs (fun _ hn _ => Frame.orbit hn) ⟨geometry_base,hc,hs⟩
end Inhomogeneous
