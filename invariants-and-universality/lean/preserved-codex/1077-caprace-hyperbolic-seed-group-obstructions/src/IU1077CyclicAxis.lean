import IU1077FiniteAxis
import Mathlib.GroupTheory.Transfer
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Development Function Subgroup Set

variable {L : Stage} (h : Eligible L) (K : Subgroup L.Q) [Infinite K]
    (g : K) [hi : (zpowers g).FiniteIndex]
include h

/-- A conjugation taking one power of the axis generator to another
preserves it. All elements are torsion-free in this subgroup. -/
theorem axis_rigid (x : K) (i j : ℤ) (e : MulAut.conj x (g^i) = g^j) : i = j := by
  have ng : ¬ IsOfFinOrder g := by
    intro t
    have : Finite K := (finite_iff_finite_and_finiteIndex (zpowers g)).mpr
      ⟨t.finite_zpowers,hi⟩
    exact _root_.not_finite K
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr ng
  by_cases ex : x = 1
  · rw [ex,map_one] at e
    exact inj e
  obtain ⟨m,hm,_,k,ek⟩ := exists_pow_mem_of_index_ne_zero hi.index_ne_zero x
  dsimp only at ek
  have nz : k ≠ 0 := by
    intro hk
    rw [hk,zpow_zero] at ek
    exact ex (elementary_torsion_free h K g x
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,ek.symm⟩))
  have fix : MulAut.conj x (g^k) = g^k := by
    rw [ek,MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
    exact (Commute.refl x).pow_right _
  have same : g^(j*k) = g^(i*k) := by
    rw [zpow_mul,← e,← map_zpow,← zpow_mul,mul_comm i k,zpow_mul,map_zpow,fix]
  exact (mul_right_cancel₀ nz (inj same)).symm

include g in
/-- Transfer to the finite-index cyclic core is injective. -/
theorem elementary_cyclic : IsCyclic K := by
  let C := (zpowers g).normalCore
  have le : C ≤ zpowers g := normalCore_le _
  have : IsCyclic C := Subgroup.isCyclic_of_le le
  let : CommGroup C := IsCyclic.commGroup
  have key (x : K) (k : ℕ) (y : K) (hy : y⁻¹*x^k*y ∈ C) : y⁻¹*x^k*y = x^k := by
    have hx : x^k ∈ C := by
      simpa only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using
        (show C.Normal from inferInstance).conj_mem _ hy y
    obtain ⟨i,ei⟩ := le hx
    obtain ⟨j,ej⟩ := le hy
    dsimp only at ei ej
    have eq := axis_rigid h K g y⁻¹ i j (by rw [ei,ej,MulAut.conj_apply,inv_inv])
    rw [← ej,← ei,eq]
  apply isCyclic_of_injective (MonoidHom.transfer (MonoidHom.id C))
  apply (injective_iff_map_eq_one _).mpr
  intro x eq
  rw [MonoidHom.transfer_eq_pow _ x (key x)] at eq
  have pow : x^C.index = 1 := congrArg (fun y : C => y.val) eq
  exact elementary_torsion_free h K g x
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨C.index,Nat.pos_of_ne_zero (finiteIndex_iff.mp (inferInstance : C.FiniteIndex)),pow⟩)

end
end IU1077.Cap.Filling
