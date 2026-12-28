import IU1077PowerHyperbolic
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {p : ℕ} (hp : Nat.Prime p)
include hp

theorem prime_axis {x y : L.Q} (t : x^p = 1) (c : axisGroup x = zpowers x)
    (m : y ∈ zpowers x) (ne : y ≠ 1) :
    orderOf y = p ∧ axisGroup y = zpowers y := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have yt : y^p = 1 := by
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp m
    rw [← zpow_natCast,← zpow_mul,mul_comm i,zpow_mul,zpow_natCast,t,one_zpow]
  have yo := orderOf_eq_prime yt ne
  have nx : x ≠ 1 := by
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp m
    exact fun e => ne (by rw [e,one_zpow])
  have := (isOfFinOrder_iff_pow_eq_one.mpr (show ∃ n : ℕ, 0 < n ∧ x^n = 1 from
    ⟨p,hp.pos,t⟩)).finite_zpowers
  have k : zpowers y = zpowers x :=
    Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr m)
      (by rw [Nat.card_zpowers,Nat.card_zpowers,yo,orderOf_eq_prime t nx])
  refine ⟨yo,le_antisymm ?_ (zpowers_le.mpr (along _).property)⟩
  intro z hz
  have mx : x ∈ zpowers y := by rw [k]; exact mem_zpowers _
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp mx
  have u : Commute z y := mem_centralizer_singleton_iff.mp hz
  rw [k,← c]
  apply mem_centralizer_singleton_iff.mpr
  rw [← hi]
  exact u.zpow_right _

theorem filled_axes {x y : L.Q} (t : x^p = 1) (c : axisGroup x = zpowers x)
    (m : ∃ z ∈ zpowers x, IsConj z y) (ne : y ≠ 1) :
    orderOf y = p ∧ axisGroup y = zpowers y := by
  obtain ⟨z,hz,hy⟩ := m
  obtain ⟨b,rfl⟩ := isConj_iff.mp hy
  let k := MulAut.conj b
  have e : axisGroup (k x) = zpowers (k x) := by
    rw [← conjugate_axis,c,MonoidHom.map_zpowers]
    rfl
  apply prime_axis hp (x := k x) (by rw [← map_pow,t,map_one]) e _ ne
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hz
  change k (x^i) ∈ zpowers (k x)
  rw [map_zpow]
  exact zpow_mem (mem_zpowers _) _

end
end IU1077.Cap.Filling
