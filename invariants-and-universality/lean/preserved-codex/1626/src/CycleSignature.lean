module
public import KunenBorelRectanglesExact
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Cardinal
open Function

/-! §16.2.6. Each symbol j has arity n j + 1. The same sort index
is used on the two sides, even within one symbol. -/

variable {I J : Type} (n : J → ℕ) (src : ∀ j, Fin (n j + 1) → I) (out : J → I)

abbrev Operations (A : I → Type) [∀ i, AddCommGroup (A i)] :=
  ∀ j, MultilinearMap ℤ (fun k => A (src j k)) (A (out j))

/-- A single Borel host for all abstract guests of the specified size.
Only the host carries a measurable structure. -/
def Universal (K : Type) (n : J → ℕ) (src : ∀ j, Fin (n j + 1) → I) (out : J → I) : Prop :=
  ∃ (H : I → Type) (h : ∀ i, AddCommGroup (H i)) (m : ∀ i, MeasurableSpace (H i)),
    letI := h
    letI := m
    (∀ i, StandardBorelSpace (H i)) ∧
    (∀ i, Measurable (fun p : H i × H i => p.1 + p.2)) ∧
    (∀ i, Measurable (fun x : H i => -x)) ∧
    ∃ F : Operations n src out H, (∀ j, Measurable (F j)) ∧
      ∀ (A : I → Type) [∀ i, AddCommGroup (A i)], (∀ i, #(A i) ≤ #K) →
        ∀ G : Operations n src out A, ∃ e : ∀ i, A i →ₗ[ℤ] H i,
          (∀ i, Injective (e i)) ∧
          ∀ j x, F j (fun k => e (src j k) (x k)) = e (out j) (G j x)

end InvariantsUniversality.BorelCycles
