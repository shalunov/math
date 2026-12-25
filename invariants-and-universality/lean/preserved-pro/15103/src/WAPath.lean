import WDot
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

/-!
The nonunital algebra of paths on four successive spaces k, k^(I), k, k.
Each row and column has finite support. The commutator gives the Lie witness.
-/
noncomputable section
namespace Width
open Width15103
universe u
abbrev Paths (k I : Type u) [Zero k] :=
  ((I →₀ k) × k) × ((I →₀ k) × k) × ((I →₀ k) × k)

namespace Paths
variable {I k : Type u} [Field k]

/-- Coordinates in the order (12, 34), (23, 13), (24, 14). -/
def mul (a b : Paths k I) : Paths k I :=
  ((0, 0), (0, dot a.1.1 b.2.1.1), b.1.2 • a.2.1.1,
   a.2.1.2 * b.1.2 + dot a.1.1 b.2.2.1)

def prod : Paths k I →ₗ[k] Paths k I →ₗ[k] Paths k I :=
  LinearMap.mk₂ k mul
    (by intros; simp [mul, add_mul, smul_add, add_add_add_comm])
    (by intros; simp [mul, mul_add, mul_assoc]; exact smul_comm _ _ _)
    (by intros; simp [mul, mul_add, add_smul, add_add_add_comm])
    (by intros; simp [mul, mul_smul, mul_add, mul_left_comm])

theorem assoc (x y t : Paths k I) : prod (prod x y) t = prod x (prod y t) := by
  simp [prod, mul, mul_comm]


section
variable {X : Type u} [AddCommGroup X] [Module k X]

def antisym (p : X →ₗ[k] X →ₗ[k] X) : X →ₗ[k] X →ₗ[k] X := p - p.flip

theorem antisymJacobi (p : X →ₗ[k] X →ₗ[k] X)
    (h : ∀ x y t, p (p x y) t = p x (p y t)) (x y t : X) :
    antisym p (antisym p x y) t + antisym p (antisym p y t) x +
      antisym p (antisym p t x) y = 0 := by
  simp only [antisym, LinearMap.sub_apply, LinearMap.flip_apply, map_sub, h]
  abel
end

def comm : Paths k I →ₗ[k] Paths k I →ₗ[k] Paths k I :=
  antisym (prod (k := k) (I := I))

theorem comm_eq (x y : Paths k I) : comm x y = prod x y - prod y x := rfl

theorem alternating (x : Paths k I) : comm x x = 0 := by rw [comm_eq, sub_self]

theorem jacobi (x y t : Paths k I) :
    comm (comm x y) t + comm (comm y t) x + comm (comm t x) y = 0 :=
  antisymJacobi (X := Paths k I) (k := k) (prod (k := k) (I := I)) (assoc (k := k) (I := I)) x y t

end Paths
end Width
