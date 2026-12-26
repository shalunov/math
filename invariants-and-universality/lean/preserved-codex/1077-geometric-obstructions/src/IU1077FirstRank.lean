import IU1077SecondContact
import Mathlib.GroupTheory.SpecificGroups.Dihedral
set_option autoImplicit false
namespace IU1077.Graded
open Presentation Function Subgroup DihedralGroup

/-- Detect the exponents twice in the infinite dihedral group, first
killing the other letter and then sending it to a reflection. -/
theorem letter_powers (i j : Fin 2) (hne : i ≠ j) (m n : ℤ)
    (he : (FreeGroup.of i : F₂)⁻¹ * FreeGroup.of j ^ m * FreeGroup.of i =
      FreeGroup.of j ^ n) : m = 0 := by
  have h (s : DihedralGroup 0) :
      s⁻¹*r (m : ZMod 0)*s = r (n : ZMod 0) := by
    let f : F₂ →* DihedralGroup 0 := FreeGroup.lift (fun k => if k = j then r 1 else s)
    have h₁ : f (FreeGroup.of i) = s := FreeGroup.lift_apply_of.trans (ite_eq_right hne)
    have h₂ : f (FreeGroup.of j) = r 1 := FreeGroup.lift_apply_of.trans (ite_eq_left rfl)
    have hh := congrArg f he
    rw [map_mul,map_mul,map_inv,map_zpow,map_zpow,h₁,h₂,r_one_zpow,r_one_zpow] at hh
    exact hh
  have ht := h 1
  rw [inv_one,one_mul,mul_one,r.injEq] at ht
  have hs := h (sr 0)
  rw [inv_sr,sr_mul_r,sr_mul_sr,zero_add,zero_sub,r.injEq] at hs
  change m = n at ht
  change -m = n at hs
  omega

namespace Parameters
variable (P : Parameters)

theorem initial_inj : Injective (P.q 0) := by
  intro u v h
  have hs : P.kernel (P.catalog 0) ≤ ⊥ := by
    rw [kernel,catalog,Set.image_empty]
    exact normalClosure_le_normal (Set.empty_subset _)
  exact inv_mul_eq_one.mp (mem_bot.mp (hs (QuotientGroup.eq.mp h)))

theorem no_initial_cross {A : Word} (ha : A.length = 1) (i : Fin 2) :
    ¬ P.crossing 0 A i := by
  obtain ⟨⟨j,s⟩,rfl⟩ := List.length_eq_one_iff.mp ha
  have hs : zpowers (value (P.q 0) [(j,s)]) = zpowers (P.q 0 (FreeGroup.of j)) := by
    cases s
    · change zpowers (P.q 0 (FreeGroup.of j)⁻¹) = _
      rw [map_inv,zpowers_inv]
    rfl
  unfold crossing
  dsimp only
  rw [hs]
  rintro ⟨hne,z,hz,hz',hc⟩
  have hij : i ≠ j := fun e => hne (by rw [e]; exact mem_zpowers _)
  obtain ⟨m,rfl⟩ := mem_zpowers_iff.mp hz
  obtain ⟨n,hn⟩ := mem_zpowers_iff.mp hc
  have he : (FreeGroup.of i : F₂)⁻¹ * FreeGroup.of j ^ m * FreeGroup.of i =
      FreeGroup.of j ^ n := P.initial_inj (by
        rw [map_mul,map_mul,map_inv,map_zpow,map_zpow,hn])
  exact hz' (by rw [letter_powers i j hij m n he,zpow_zero])

end Parameters
end IU1077.Graded
