import IU1077PrimeStage
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {x : L.Q} (c : (range (conjBy x)).Finite)
include c

theorem trapped_power (y : L.Q) : ∃ i : ℤ, i ≠ 0 ∧ y^i ∈ axisGroup x := by
  have := c.to_subtype
  let t (i : ℤ) : range (conjBy x) := ⟨_,mem_range_self (y^i)⟩
  obtain ⟨i,j,k,e⟩ := Finite.exists_ne_map_eq_of_infinite t
  have a : MulAut.conj (y^i) x = MulAut.conj (y^j) x := congrArg Subtype.val e
  refine ⟨-j+i,fun z => k (by omega),mem_centralizer_singleton_iff.mpr ?_⟩
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj (y^(-j+i)) x = x
  rw [zpow_add,zpow_neg,map_mul,MulAut.mul_apply,a,map_inv]
  exact MulEquiv.symm_apply_apply ..

theorem trapped_axis {δ : ℕ} (hh : (metric L).FourPoint δ) (nx : ¬ IsOfFinOrder x)
    (u : L.Q) : ∃ i j : ℤ, i ≠ 0 ∧ MulAut.conj u (x^i) = x^j := by
  obtain ⟨i,hi,m⟩ := trapped_power c (MulAut.conj u x)
  have fin := (metric L).axis_index hh nx
  obtain ⟨k,hk,_,j,e⟩ := exists_pow_mem_of_index_ne_zero fin.index_ne_zero
    (⟨_,m⟩ : axisGroup x)
  refine ⟨i*(k:ℤ),j,mul_ne_zero hi (Int.ofNat_ne_zero.mpr hk.ne'),?_⟩
  rw [map_zpow,zpow_mul,zpow_natCast]
  exact congrArg Subtype.val e.symm

end
end IU1077.Cap.Filling
