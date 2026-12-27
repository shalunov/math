import IU1077DiskAngles
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence

theorem card_first : Nat.card dihedral.range = 146 := by
  let f := δ.comp dihedral.range.subtype
  have hi : Injective f := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨_,g,rfl⟩ he
    have h : δ (dihedral g) = 1 := he
    rw [← MonoidHom.comp_apply,δ_retract] at h
    exact Subtype.ext ((δ_ker _).mp h)
  have hs : Surjective f := by
    intro q
    refine ⟨⟨_,liftD q,rfl⟩,?_⟩
    exact (DFunLike.congr_fun δ_retract _).trans (liftD_spec q).1
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),DihedralGroup.nat_card]

theorem card_second : Nat.card heisenberg.range = 343 := by
  let f := η.comp heisenberg.range.subtype
  have hi : Injective f := by
    apply (injective_iff_map_eq_one _).mpr
    rintro ⟨_,g,rfl⟩ he
    have h : η (heisenberg g) = 1 := he
    rw [← MonoidHom.comp_apply,η_retract] at h
    exact Subtype.ext ((η_ker _).mp h)
  have hs : Surjective f := by
    intro q
    refine ⟨⟨_,liftH q,rfl⟩,?_⟩
    exact (DFunLike.congr_fun η_retract _).trans (liftH_spec q).2
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).trans size_H

theorem order_a (i : Slot) : orderOf (a (refl i)) = 2 :=
  orderOf_eq_prime (a_sq _) (refl_ne _)

theorem order_b (i : Slot) : orderOf (b (vec i)) = 7 :=
  orderOf_eq_prime (line7 (vec i) (List.get_mem lines i)) (vec_ne _)

/-- The two literal incident generators also yield one generator
for the vertex group, of order fourteen. -/
theorem cyclic_left (i : Slot) :
    small i = zpowers (b (vec i)*a (refl i)) ∧
    orderOf (b (vec i)*a (refl i)) = 14 := by
  let u := b (vec i)
  let v := a (refl i)
  have hc : Commute u v := mixed (vec i,refl i) (paired i)
  have hu : orderOf u = 7 := order_b i
  have hv : orderOf v = 2 := order_a i
  have eu : (u*v)^8 = u := by
    rw [hc.mul_pow,← pow_mod_orderOf u 8,← pow_mod_orderOf v 8,hu,hv]
    simp
  have ev : (u*v)^7 = v := by
    rw [hc.mul_pow,← pow_mod_orderOf u 7,← pow_mod_orderOf v 7,hu,hv]
    simp
  constructor
  · apply le_antisymm
    · apply (closure_le _).mpr
      intro x hx
      rcases hx with h|h
      · rw [show x = u from h,← eu]; exact pow_mem (mem_zpowers _) _
      rw [show x = v from h,← ev]; exact pow_mem (mem_zpowers _) _
    exact zpowers_le.mpr ((small i).mul_mem
      (subset_closure (Set.mem_insert _ _))
      (subset_closure (Set.mem_insert_of_mem _ rfl)))
  rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hu,hv]; decide),hu,hv]

theorem card_third (i : Slot) : Nat.card (small i) = 14 := by
  rw [(cyclic_left i).1,Nat.card_zpowers,(cyclic_left i).2]

theorem cosets {v : V} {H : Subgroup E} (h : H ≤ v.K) :
    Nat.card (Q ⧸ H.map ρ) * Nat.card H = 50078 := by
  rw [← index_eq_card,Nat.card_congr (localImage h).toEquiv,index_mul_card,size_Q]

end Incidence

end
end IU1077.Cap.Development
