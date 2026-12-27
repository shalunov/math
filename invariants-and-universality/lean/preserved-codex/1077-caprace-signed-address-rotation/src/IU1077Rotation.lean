import IU1077TieReadback
import Mathlib.GroupTheory.Perm.Cycle.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- Cyclic successor without any nonemptiness requirement on the carrier. -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by have := i.isLt; split <;> omega⟩

/-- The exterior uses the predecessor of its forward index. -/
def cyclicPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1, by have := i.isLt; split <;> omega⟩

theorem prev_next {n : ℕ} (i : Fin n) : cyclicPrev (cyclicNext i) = i := by
  apply Fin.ext
  have hi : i.val < n := i.isLt
  simp only [cyclicPrev, cyclicNext]
  split_ifs <;> first | contradiction | omega

theorem next_prev {n : ℕ} (i : Fin n) : cyclicNext (cyclicPrev i) = i := by
  apply Fin.ext
  have hi : i.val < n := i.isLt
  simp only [cyclicPrev, cyclicNext]
  split_ifs <;> omega

theorem prev_rev {n : ℕ} (i : Fin n) : cyclicPrev i.rev = (cyclicNext i).rev := by
  apply Fin.ext
  have hi : i.val < n := i.isLt
  simp only [cyclicPrev, cyclicNext, Fin.val_rev]
  split_ifs <;> omega

/-- The signed face successor, using the same indexing as atSide. -/
def sigma : Equiv.Perm D.Address where
  toFun
    | .inl (u,j) => .inl (u,following j)
    | .inr k => .inr (cyclicPrev k)
  invFun
    | .inl (u,j) => .inl (u,following (following j))
    | .inr k => .inr (cyclicNext k)
  left_inv := by
    rintro (⟨u,j⟩|k)
    · fin_cases j <;> rfl
    · exact congrArg Sum.inr (next_prev k)
  right_inv := by
    rintro (⟨u,j⟩|k)
    · fin_cases j <;> rfl
    · exact congrArg Sum.inr (prev_next k)

theorem sigma_triangle (u : D.Face) (j : Fin 3) :
    D.sigma (.inl (u,j)) = .inl (u,following j) := rfl

theorem sigma_exterior (k : Fin D.perimeter.length) :
    D.sigma (.inr k) = .inr (cyclicPrev k) := rfl

theorem inverse_triangle (u : D.Face) (j : Fin 3) :
    D.sigma.symm (.inl (u,j)) = .inl (u,following (following j)) := rfl

theorem inverse_exterior (k : Fin D.perimeter.length) :
    D.sigma.symm (.inr k) = .inr (cyclicNext k) := rfl

/-- The original involution on side addresses. -/
def tau : Equiv.Perm D.Address := ⟨D.pair,D.pair,D.matching.1,D.matching.1⟩

theorem tau_pair (a : D.Address) :
    D.tau a = D.pair a ∧ D.tau (D.tau a) = a ∧ D.tau a ≠ a ∧
    D.atSide (D.tau a) = D.reverseArrow (D.atSide a) :=
  ⟨rfl,D.matching.1 a,D.matching.2 a,D.pair_read a⟩

/-- Cross the paired edge first, then follow that face. -/
def rho : Equiv.Perm D.Address := D.tau.trans D.sigma

theorem rho_apply (a : D.Address) : D.rho a = D.sigma (D.pair a) := rfl

theorem rho_inverse (a : D.Address) : D.rho.symm a = D.pair (D.sigma.symm a) := rfl

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
