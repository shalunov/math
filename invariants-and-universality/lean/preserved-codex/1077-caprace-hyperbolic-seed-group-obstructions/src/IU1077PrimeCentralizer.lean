import IU1077PrimeSupport
import Mathlib.Algebra.Field.ZMod
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical Pointwise
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Subgroup
variable (P : Parameters)

local instance : Fact (P.p.val.Prime) := ⟨P.p.property⟩
variable (hr : Injective (read P.relator))
include hr

theorem only_axis {u : P.Ext} {i j : P.Label}
    (a : P.modLog u i ≠ 0) (b : P.modLog u j ≠ 0) : i = j := by
  have e : P.out u ≠ 1 := fun h => a ((P.log_kernel hr _).mp h i)
  obtain ⟨k,_,hk⟩ := P.log_axis hr e
  exact (of_not_not (fun ne => a (hk i ne))).trans (of_not_not (fun ne => b (hk j ne))).symm

theorem axial_zero {u v : P.Ext} {i : P.Label} (h : Commute u v)
    (a : P.modLog u i ≠ 0) (b : P.modLog v i = 0) : P.out v = 1 := by
  by_contra hn
  obtain ⟨j,hj,_⟩ := P.log_axis hr hn
  have ne : i ≠ j := by rintro rfl; contradiction
  have e : P.modLog u j = 0 := by
    by_contra e; exact ne (P.only_axis hr a e)
  exact ne (P.only_axis hr (u := u*v) (i := i) (j := j)
    (by rw [P.log_mul hr h,b,add_zero]; exact a)
    (by rw [P.log_mul hr h,e,zero_add]; exact hj))

theorem prime_centralizer {g y : P.GroupAtInfinity} (hg : g ≠ 1) (h : Commute g y) :
    y ∈ zpowers g := by
  obtain ⟨u,rfl⟩ := proj_onto P.limitMap (QuotientGroup.mk'_surjective _) g
  obtain ⟨v,rfl⟩ := proj_onto P.limitMap (QuotientGroup.mk'_surjective _) y
  have c := P.lift_commute hr h
  obtain ⟨i,a,_⟩ := P.log_axis hr hg
  let r := P.modLog v i / P.modLog u i
  let n := ZMod.val r
  have en : (n : P.Fr) = r := ZMod.natCast_zmod_val r
  have eq : P.out (v*(u^n)⁻¹) = 1 := by
    apply P.axial_zero hr (c.mul_right ((Commute.refl u).pow_right n).inv_right) a
    rw [P.log_mul hr (c.symm.pow_right n).inv_right,P.log_inv hr,P.log_pow hr,en]
    unfold r
    rw [div_mul_cancel₀ _ a,add_neg_cancel]
  rw [map_mul,map_inv,map_pow] at eq
  exact (mul_inv_eq_one.mp eq).symm ▸ pow_mem (mem_zpowers (P.out u)) n

theorem finite_prime {H : Subgroup P.GroupAtInfinity} (h : H ≠ ⊥) [Finite H] :
    ∃ g ∈ H, g ≠ 1 ∧ H = zpowers g ∧ Nat.card H = P.p.val := by
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr h
  have pgrp : IsPGroup P.p.val H := fun g =>
    ⟨1,by rw [pow_one]; exact Subtype.ext (P.exponent g.val)⟩
  have := pgrp.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : center H)
  have nz : z.val.val ≠ 1 := fun e => hz (Subtype.ext (Subtype.ext e))
  have eq : H = zpowers z.val.val := by
    apply le_antisymm _ (zpowers_le.mpr z.val.property)
    intro y hy
    exact P.prime_centralizer hr nz (congrArg Subtype.val
      (mem_center_iff.mp z.property ⟨y,hy⟩).symm)
  exact ⟨_,z.val.property,nz,eq,by rw [eq,P.cyclic_size nz]⟩

/-- The full normalizer coincides with the nontrivial cyclic subgroup.
No restriction to short conjugators is used. -/
theorem period_normalizer {g y : P.GroupAtInfinity} (hg : g ≠ 1)
    (h : y*g*y⁻¹ ∈ zpowers g) : y ∈ zpowers g := by
  have hc := P.conjugate_zpowers (mem_zpowers g) hg h
  have le : zpowers y ≤ normalizer (zpowers g : Set P.GroupAtInfinity) := zpowers_le.mpr hc
  have a : (↑(zpowers g) * ↑(zpowers y) : Set P.GroupAtInfinity).Finite :=
    (Set.finite_coe_iff.mp (P.finite_order g).finite_zpowers).mul
      (Set.finite_coe_iff.mp (P.finite_order y).finite_zpowers)
  rw [← coe_mul_of_right_le_normalizer_left _ _ le] at a
  have := Set.finite_coe_iff.mpr a
  have n : zpowers g ⊔ zpowers y ≠ ⊥ := by
    intro e
    have t : g ∈ zpowers g ⊔ zpowers y := mem_sup_left (mem_zpowers g)
    exact hg (mem_bot.mp (e ▸ t))
  obtain ⟨_,_,_,_,size⟩ := P.finite_prime hr n
  have eq : zpowers g = zpowers g ⊔ zpowers y :=
    Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [size,P.cyclic_size hg])
  exact eq.symm ▸ (show y ∈ zpowers g ⊔ zpowers y from mem_sup_right (mem_zpowers y))

end
end IU1077.Graded.Parameters
