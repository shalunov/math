import WAPath
import WAlgebraDefs

noncomputable section
namespace Width.Paths
open Width15103
universe u
variable {I k : Type u} [Field k]

def top : Paths k I := ((0, 0), (0, 0), 0, 1)

theorem top_ne : (top : Paths k I) ≠ 0 := by
  intro h
  exact one_ne_zero (α := k) (congrArg (fun a : Paths k I ↦ a.2.2.2) h)

def combine (lie : Bool) : Paths k I →ₗ[k] Paths k I →ₗ[k] Paths k I :=
  if lie then comm else prod

theorem top_killed (lie : Bool) (x : Paths k I) :
    combine lie top x = 0 ∧ combine lie x top = 0 := by
  cases lie <;> simp [combine, comm_eq, prod, mul, top]

theorem layer (lie : Bool) (x y t : Paths k I) :
    ∃ c : k, combine lie (combine lie x y) t = c • top := by
  refine ⟨(combine lie (combine lie x y) t).2.2.2, ?_⟩
  cases lie <;> simp [combine, comm_eq, prod, mul, top]
  rfl

theorem diagonal (lie : Bool) : AlgDiag (combine lie (k := k) (I := I)) I := by
  refine ⟨fun i ↦ ((Finsupp.single i 1, 0), (0, 0), 0, 0),
    fun i ↦ ((0, 0), (Finsupp.single i 1, 0), 0, 0),
    ((0, 0), (0, 1), 0, 0), ((0, 1), (0, 0), 0, 0), ?_, ?_, ?_⟩
  · intro i
    cases lie <;> simp [combine, comm_eq, prod, mul]
    rfl
  · intro i j h
    cases lie <;> simp [combine, comm_eq, prod, mul, Finsupp.single_eq_of_ne h]
  · cases lie <;> simp [combine, comm_eq, prod, mul]

end Width.Paths
