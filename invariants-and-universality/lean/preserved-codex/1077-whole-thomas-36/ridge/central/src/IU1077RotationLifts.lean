import IU1077TubeControl
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G E : Type} [Group G] [Group E] {K : ℕ}

open Alphabet
variable {W : Alphabet G} {w : G} {n : ℕ}

/-- A checked spinning family with primitive stabilizer. -/
structure Rotation (W : Alphabet G) (w : G) (n : ℕ) where
  S : Spin G 0
  wheel_eq : S.R = wheel w n
  local_bound : S.LocalBound W
  regular : ¬ IsOfFinOrder (w^n)
  detect : ∀ a, S.R 1 = S.R a → a ∈ zpowers w

variable (F : Rotation W w n) (π : E →* G) (onto : Surjective π)
    (cent : π.ker ≤ Subgroup.center E) {r : E} (eq : π r = w^n)

include F onto cent eq in
theorem same_wheel {a b : E} (e : F.S.R (π a) = F.S.R (π b)) :
    wheel r 1 a = wheel r 1 b := by
  have k := (F.S.spin_left _ _ (π a)⁻¹).mpr e
  rw [inv_mul_cancel,← map_inv,← map_mul] at k
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp (F.detect _ k)
  obtain ⟨v,hv⟩ := onto w
  have c : Commute (a⁻¹*b) r := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [same_bracket π cent (a := v^j) (b := v^n)
      (by rw [map_zpow,hv,hj]) (by rw [map_pow,hv,eq])]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (((Commute.refl v).zpow_left j).pow_right n)
  have d : MulAut.conj (a⁻¹*b) r = r := by
    rw [MulAut.conj_apply,c.eq,mul_inv_cancel_right]
  rw [wheel,wheel,pow_one]
  conv => rhs; rw [show b = a*(a⁻¹*b) by group,map_mul,MulAut.mul_apply,d]

include F eq in
theorem wheel_over {a x : E} (hx : x ∈ wheel r 1 a) :
    π x ∈ F.S.R (π a) ∧ (π x = 1 → x = 1) := by
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hx
  rw [pow_one,map_zpow,MulAut.conj_apply,map_mul,map_mul,map_inv,eq]
  refine ⟨by rw [F.wheel_eq]; exact zpow_mem (mem_zpowers _) _,?_⟩
  intro z
  have m : (MulAut.conj (π a)) ((w^n)^k) = 1 := (map_zpow _ _ _).trans z
  have j : (w^n)^k = 1 := (MulAut.conj (π a)).injective (m.trans (map_one _).symm)
  by_cases i : k = 0
  · rw [i,zpow_zero]
  exact (F.regular (isOfFinOrder_iff_zpow_eq_one.mpr ⟨k,i,j⟩)).elim

end
end IU1077.Spin
