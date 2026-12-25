import Native
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

def DenseWords {m : ℕ} (D : (Fin m → PrefixName) → Prop) : Prop :=
  ∀ (x : Fin m → PrefixName) (L : ℕ),
    ∃ (y : Fin m → PrefixName) (N : ℕ), L ≤ N ∧ (∀ i k, k < L → y i k = x i k) ∧
      ∀ z : Fin m → PrefixName, (∀ i k, k < N → z i k = y i k) → D z

end InvariantsUniversality.SmoothFiber9416.JumpCode
