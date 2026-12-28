import IU1077MixedNormal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {δ : ℕ} (hh : (metric L).FourPoint δ)
include hh
theorem central_transfer (free : ∀ x : L.Q, IsOfFinOrder x → x = 1)
    {x : L.Q} (nx : ¬ IsOfFinOrder x) : IsCyclic (axisGroup x) := by
  let C := zpowers (along x)
  have : C.FiniteIndex := (metric L).axis_index hh nx
  let : CommGroup C := IsCyclic.commGroup
  have key (a : axisGroup x) (k : ℕ) (b : axisGroup x) (hb : b⁻¹*a^k*b ∈ C) :
      b⁻¹*a^k*b = a^k := by
    obtain ⟨n,e⟩ := mem_zpowers_iff.mp hb
    have c : Commute b (along x) :=
      Subtype.ext (mem_centralizer_singleton_iff.mp b.property)
    have v := (c.zpow_right n).eq
    rw [e,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at v
    exact mul_right_cancel v.symm
  apply isCyclic_of_injective (MonoidHom.transfer (MonoidHom.id C))
  apply (injective_iff_map_eq_one _).mpr
  intro u eq
  rw [MonoidHom.transfer_eq_pow _ u (key u)] at eq
  have p : u^C.index = 1 := congrArg (fun y : C => y.val) eq
  apply Subtype.ext
  exact free _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨C.index,
    Nat.pos_of_ne_zero (finiteIndex_iff.mp (inferInstance : C.FiniteIndex)),congrArg Subtype.val p⟩)

theorem common_power {x : L.Q} (nx : ¬ IsOfFinOrder x) (c : (range (conjBy x)).Finite)
    {y : L.Q} (ny : ¬ IsOfFinOrder y) :
    ∃ k : ℤ, k ≠ 0 ∧ Commute y (x^k) := by
  obtain ⟨n,hn,m⟩ := trapped_power c y
  have fin := (metric L).axis_index hh nx
  obtain ⟨i,hi,_,k,e⟩ := exists_pow_mem_of_index_ne_zero fin.index_ne_zero
    (⟨_,m⟩ : axisGroup x)
  have v : x^k = (y^n)^i := congrArg Subtype.val e
  refine ⟨k,?_,by rw [v]; exact ((Commute.refl y).zpow_right _).pow_right _⟩
  intro z
  rw [z,zpow_zero] at v
  exact inf_zpower ny hn (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hi,v.symm⟩)

end
end IU1077.Cap.Filling
