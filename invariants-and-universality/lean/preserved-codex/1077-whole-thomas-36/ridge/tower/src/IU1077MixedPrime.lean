import IU1077OrbitPrime
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

def PrimeTorsion (L : Stage) := ∀ x : L.Q, x ≠ 1 → IsOfFinOrder x → PrimeOrbit x
variable (o : PrimeTorsion L)
include o

theorem mixed_finite : PrimeFinite L := by
  intro H fin
  apply finite_orbits
  intro x nx
  have ne : x.val ≠ 1 := fun e => nx (Subtype.ext e)
  have ox := o x.val ne (H.subtype.isOfFinOrder (isOfFinOrder_of_finite x))
  have order : orderOf x.val = orderOf x := orderOf_injective H.subtype Subtype.coe_injective x
  refine ⟨by rw [← order]; exact ox.prime,by rw [← order]; exact ox.odd,?_⟩
  intro y m
  obtain ⟨i,t⟩ := mem_zpowers_iff.mp m
  have my : y.val ∈ zpowers x.val := ox.rigid y.val (mem_zpowers_iff.mpr
    ⟨i,by rw [MulAut.conj_apply]; simpa only [MulAut.conj_apply,coe_mul,coe_inv,coe_zpow] using
      congrArg Subtype.val t⟩)
  obtain ⟨k,e⟩ := mem_zpowers_iff.mp my
  exact mem_zpowers_iff.mpr ⟨k,Subtype.ext (by rw [coe_zpow,e])⟩

theorem mixed_commute {x y : L.Q} (nx : x ≠ 1) (fx : IsOfFinOrder x)
    (k : Commute x y) : IsOfFinOrder y :=
  fx.of_mem_zpowers ((o x nx fx).rigid y (by
    rw [MulAut.conj_apply,k.symm.eq,mul_inv_cancel_right]
    exact mem_zpowers _))

theorem mixed_classes {δ : ℕ} (hh : (metric L).FourPoint δ)
    {u v : L.Q} (nu : u ≠ 1) (fu : IsOfFinOrder u) (nv : ¬ IsOfFinOrder v) :
    icc L.Q := by
  intro x nx c
  have inf : ¬ IsOfFinOrder x := by
    intro fx
    obtain ⟨i,hi,m⟩ := trapped_power c v
    exact inf_zpower nv hi (mixed_commute o nx fx
      (show Commute (v^i) x from mem_centralizer_singleton_iff.mp m).symm)
  obtain ⟨i,j,hi,s⟩ := trapped_axis c hh inf u
  have it (k : ℕ) : x^(j^k) = MulAut.conj (u^k) (x^(i^k)) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,pow_zero,map_one]; rfl
    | succ k ih =>
      rw [pow_succ' u,map_mul,MulAut.mul_apply,pow_succ i,zpow_mul,map_zpow,← ih,
        ← zpow_mul,mul_comm (j^k),zpow_mul,map_zpow,s,← zpow_mul,pow_succ' j]
  have t := it (orderOf u)
  rw [pow_orderOf_eq_one,map_one] at t
  have ji : j = i := (o u nu fu).odd.pow_injective (injective_zpow_iff_not_isOfFinOrder.mpr inf t)
  rw [ji,MulAut.conj_apply] at s
  exact inf_zpower inf hi (mixed_commute o nu fu (mul_inv_eq_iff_eq_mul.mp s))

end
end IU1077.Cap.Filling
