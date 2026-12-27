import IU1077OrbitCorrection
import IU1077SeedGrowth
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Route

/-- An element of finite order in the kernel would give a clock on
every vertex orbit. Correct its integral edge differences on the finite
set needed by a null-homotopy of a power. Summing over the power
forces zero, while the clock advances by one on the original path. -/
theorem remove_seed_torsion {x : E} (hs : x ∈ Seed) (h : IsOfFinOrder x) : x = 1 := by
  by_contra hn
  have hl : 1 < orderOf x := lt_of_le_of_ne h.orderOf_pos
    (Ne.symm (mt orderOf_eq_one_iff.mp hn))
  let _ : Fact (1 < orderOf x) := ⟨hl⟩
  obtain ⟨p,hp⟩ := realize_weight .a .a x
  obtain ⟨F,hF⟩ := torsion_chain h p hp
  obtain ⟨c,ht,hc,hk⟩ := closed_lift h hs F
  have ha := ht.integrate p 1
  rw [hF c hc hk,Int.cast_zero,hp,one_mul] at ha
  have hh := tick h hs .a 1
  rw [mul_one] at hh
  rw [hh,add_sub_cancel_left] at ha
  exact zero_ne_one ha

theorem no_torsion (u : Seed) (h : IsOfFinOrder u) : u = 1 := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact Subtype.ext (remove_seed_torsion u.property (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,hn,congrArg (fun x : Seed => x.val) he⟩))

theorem torsion_free : IsMulTorsionFree Seed := by
  constructor
  intro n hn a b hc he
  apply mul_inv_eq_one.mp
  apply no_torsion
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n,Nat.pos_of_ne_zero hn,by rw [hc.inv_right.mul_pow,inv_pow,he,mul_inv_cancel]⟩

theorem finite_injective (K : Subgroup E) [Finite K] : Injective (ρ.comp K.subtype) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have hs : g.val ∈ Seed := (mem_seed _).mpr hg
  exact Subtype.ext (remove_seed_torsion hs (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,(isOfFinOrder_of_finite g).orderOf_pos,congrArg (fun t : K => t.val)
      (pow_orderOf_eq_one g)⟩))

theorem seed_properties :
    Seed.index = 50078 ∧ Group.FG Seed ∧ Kazhdan Seed ∧ Infinite Seed ∧
    ¬ IsCyclic Seed ∧ IsMulTorsionFree Seed :=
  ⟨exact_index,seed_fg,kernel_property,infinite_seed,noncyclic_seed,torsion_free⟩

end Straight

end
end IU1077.Cap.Development
