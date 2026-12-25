import MarkerClosure
import MarkerPerfect
import NaturalModels

open FirstOrder
open scoped FirstOrder
namespace IU.Ch5.Marker
variable {L : Language.{0,0}} {M : Type} [L.Structure M]

/-- Finite complete types coded in Cantor space in the ambient model. -/
structure Coding (L : Language.{0,0}) (M : Type) [L.Structure M] where
  code : ∀ n : ℕ, (Fin n → M) → RealCode
  closed : ∀ n, IsClosed (Set.range (code n))
  equal : ∀ n x y, code n x = code n y ↔ ∀ φ : L.Formula (Fin n), φ.Realize x ↔ φ.Realize y
  test : ∀ n, L.Formula (Fin n) → RealCode → Bool
  continuous_test : ∀ n φ, Continuous (test n φ)
  truth : ∀ n φ x, test n φ (code n x) = true ↔ φ.Realize x
  proj : ∀ {n k}, (Fin k → Fin n) → RealCode → RealCode
  continuous_proj : ∀ {n k} (a : Fin k → Fin n), Continuous (proj a)
  project : ∀ {n k} (a : Fin k → Fin n) (x : Fin n → M), proj a (code n x) = code k (x ∘ a)
  extend : ∀ n (x y : Fin n → M), code n x = code n y → ∀ z : M, ∃ w : M,
    code (n+1) (Fin.cons z x) = code (n+1) (Fin.cons w y)

variable (D : Coding L M)

/-- A step either witnesses one formula or realizes the requested complete type. -/
def Request {k : ℕ} (task : Option (L.Formula (Fin (k+1)))) (q : RealCode)
    (x : Fin k → M) (z : M) : Prop :=
  match task with
  | none => D.code (k+1) (Fin.cons z x) = q
  | some φ => φ.Realize (Fin.cons z x)

structure Chooser (D : Coding L M) where
  step : ∀ {n k : ℕ}, (Fin k → Fin n) → Option (L.Formula (Fin (k+1))) →
    RealCode → RealCode → RealCode
  borel : ∀ {n k : ℕ} (a : Fin k → Fin n) task, Measurable (Function.uncurry (step a task))
  spec : ∀ {n k : ℕ} (a : Fin k → Fin n) task (q : RealCode) (x : Fin n → M),
    ∃ z : M, (∀ i, z ≠ x i) ∧ D.code (n+1) (Fin.cons z x) = step a task (D.code n x) q ∧
      ((∃ y, Request D task q (x ∘ a) y) →
        (∃ i, Request D task q (x ∘ a) (x i)) ∨ Request D task q (x ∘ a) z)

end IU.Ch5.Marker
