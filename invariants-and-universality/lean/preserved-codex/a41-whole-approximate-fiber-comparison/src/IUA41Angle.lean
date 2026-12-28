import IUA41Average

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace IUA41

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I J : Type} [AddCommGroup I] [AddCommGroup J] [Fintype I] [Fintype J]

/-- Exchange of two elementary shears. For every nonzero parameter of the
second shear its commutators run through the whole central shear. -/
structure Link (A : Flips I E) (B : Flips J E) where
  Z : Flips I E
  card : Fintype.card J = 8
  k : J → I → I
  onto : ∀ j, j ≠ 0 → Function.Bijective (k j)
  left : ∀ i r x, A.op i (Z.op r x) = Z.op r (A.op i x)
  right : ∀ j r x, B.op j (Z.op r x) = Z.op r (B.op j x)
  exch : ∀ i j x, A.op i (B.op j x) = Z.op (k j i) (B.op j (A.op i x))

namespace Link

variable {A : Flips I E} {B : Flips J E} (L : Link A B)

theorem left_avg (i : I) (x : E) :
    A.op i (L.Z.avg x) = L.Z.avg (A.op i x) := by
  rw [Flips.value, Flips.value, map_smul, map_sum]
  simp_rw [L.left]

theorem right_avg (j : J) (x : E) :
    B.op j (L.Z.avg x) = L.Z.avg (B.op j x) := by
  rw [Flips.value, Flips.value, map_smul, map_sum]
  simp_rw [L.right]

theorem commute (x : E) : B.avg (L.Z.avg x) = L.Z.avg (B.avg x) := by
  rw [B.value, B.value, map_smul, map_sum]
  simp_rw [L.right_avg]

def common (x : E) := L.Z.avg (B.avg (A.avg x))

theorem left_common (i : I) (x : E) : A.op i (L.common x) = L.common x := by
  rw [common, L.left_avg, B.value, map_smul, map_sum, map_smul, map_smul, map_sum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [L.exch, A.fixed]
  rw [← show L.Z.op (L.k j i) (L.Z.avg (B.op j (A.avg x))) =
      L.Z.avg (L.Z.op (L.k j i) (B.op j (A.avg x))) from by
        rw [L.Z.value, L.Z.value, map_smul, map_sum]
        simp_rw [← L.Z.plus, add_comm (L.k j i)]]
  exact L.Z.fixed _ _

theorem right_common (j : J) (x : E) : B.op j (L.common x) = L.common x := by
  rw [common, L.right_avg, B.fixed]

theorem center_common (x : E) : L.Z.avg (L.common x) = L.common x :=
  L.Z.idempotent _

theorem radial (x : E) (ha : ∀ i, A.op i x = x) (j : J) (hj : j ≠ 0) :
    A.avg (B.op j x) = L.Z.avg (B.op j x) := by
  rw [A.value, L.Z.value]
  simp_rw [L.exch, ha]
  exact congrArg _ (Equiv.sum_comp (Equiv.ofBijective _ (L.onto j hj))
    (fun i => L.Z.op i (B.op j x)))

include L in
theorem estimate (x : E) (hx : L.common x = 0) :
    8 * ‖B.avg (A.avg x)‖^2 ≤ ‖A.avg x‖^2 := by
  classical
  let u := A.avg x
  have ha (i : I) : A.op i u = u := A.fixed i x
  have hA : A.avg u = u := A.idempotent x
  have van : L.Z.avg (B.avg u) = 0 := hx
  have h : A.avg (B.avg u) - L.Z.avg (B.avg u) =
      (8 : ℝ)⁻¹ • (u - L.Z.avg u) := by
    rw [B.value, L.card, map_smul, map_smul, map_sum, map_sum,
      ← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single (0 : J)]
    · rw [B.zero, hA]
      norm_num
    · intro j _ hj
      rw [L.radial u ha j hj, sub_self]
    · simp
  rw [van, sub_zero] at h
  change 8 * ‖B.avg u‖^2 ≤ ‖u‖^2
  rw [B.sq, ← show ⟪u, A.avg (B.avg u)⟫ = ⟪u, B.avg u⟫ by rw [← A.symm, hA],
    h, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, ← L.Z.sq]
  linarith [sq_nonneg ‖L.Z.avg u‖]


theorem common_sub_self (x : E) : L.common (x - L.common x) = 0 := by
  unfold common
  rw [map_sub, map_sub, map_sub]
  have h₁ : A.avg (L.common x) = L.common x := A.of_fixed _ (fun i => L.left_common i x)
  have h₂ : B.avg (L.common x) = L.common x := B.of_fixed _ (fun i => L.right_common i x)
  change L.common x - L.Z.avg (B.avg (A.avg (L.common x))) = 0
  rw [h₁, h₂, L.center_common, sub_self]

theorem overlap_bound (y : E) (h : L.common y = 0) :
    8 * ‖A.avg y + B.avg y‖^2 ≤ 11 * (‖A.avg y‖^2 + ‖B.avg y‖^2) := by
  have he : ⟪A.avg y, B.avg y⟫ = ⟪B.avg (A.avg y), B.avg y⟫ := by
    rw [B.symm, B.idempotent]
  rw [norm_add_sq_real, he]
  have e := L.estimate y h
  have f := real_inner_le_norm (B.avg (A.avg y)) (B.avg y)
  nlinarith [sq_nonneg (8 * ‖B.avg (A.avg y)‖ - 3 * ‖B.avg y‖), sq_nonneg ‖A.avg y‖]

private theorem square (x y : E) (c : ℝ) :
    0 ≤ ‖x‖^2 - 2 * c * ⟪y, x⟫ + c^2 * ‖y‖^2 := by
  have p := real_inner_self_nonneg (x := x - c • y)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x] at p
  linarith

theorem residual_bound (y : E) (h : L.common y = 0) :
    5 * (‖y - A.avg y‖^2 + ‖y - B.avg y‖^2) ≤
    8 * ‖(y - A.avg y) + (y - B.avg y)‖^2 := by
  have h₁ := square (A.avg y + B.avg y) y (11/8)
  rw [inner_add_right, ← A.sq, ← B.sq] at h₁
  have h₂ := square ((y - A.avg y) + (y - B.avg y)) y (5/8)
  rw [inner_add_right, ← A.residual, ← B.residual] at h₂
  have h₃ := A.residual y
  have h₄ := B.residual y
  rw [inner_sub_right, real_inner_self_eq_norm_sq, ← A.sq] at h₃
  rw [inner_sub_right, real_inner_self_eq_norm_sq, ← B.sq] at h₄
  linarith only [h₁, h₂, h₃, h₄, L.overlap_bound y h]

include L in
theorem pair (x : E) :
    5 * (‖x - A.avg x‖^2 + ‖x - B.avg x‖^2) ≤
    8 * ‖(x - A.avg x) + (x - B.avg x)‖^2 := by
  have h := L.residual_bound _ (L.common_sub_self x)
  rw [map_sub, map_sub, A.of_fixed _ (fun i => L.left_common i x),
      B.of_fixed _ (fun i => L.right_common i x), sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right] at h
  exact h

end Link
end IUA41
