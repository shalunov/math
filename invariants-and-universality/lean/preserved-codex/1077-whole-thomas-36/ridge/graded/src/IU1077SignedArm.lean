import IU1077SlideLength
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Cancellation
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

theorem spell_power (a : Fin 2 × Bool) (n : ℕ) :
    spell (replicate n a) = (spell [a])^n := by
  induction n with
  | zero => rw [replicate_zero,pow_zero]; rfl
  | succ n h =>
    rw [replicate_succ,pow_succ',← h]
    exact spell_append [a] _

theorem block_reverse (a : Fin 2 × Bool) (n : ℕ) :
    (spell (replicate n a))⁻¹ = spell (replicate n (a.1,!a.2)) := by
  rw [← inverse_block]
  rfl

theorem letter_power {i : Fin 2} {b : Bool} {x : F₂}
    (hx : x ∈ Subgroup.zpowers (of i : F₂)) (n : ℕ) :
    Commute x (spell (replicate n (i,b))) := by
  rw [spell_power]
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨k,e⟩ := Subgroup.mem_zpowers_iff.mp (letter_mem i b)
  rw [← e]
  exact (((Commute.refl _).zpow_left _).zpow_right _).pow_right _

theorem conjugate_arm (n : ℕ) (hn : 0 < n) (x : F₂) (a : Fin 2 × Bool) :
    ∃ u : Word, (spell u)⁻¹*x ∈ Subgroup.zpowers (of a.1 : F₂) ∧
      Arm n (x*spell (replicate n a)*x⁻¹) u a := by
  obtain ⟨u,r,c,e⟩ := short_arm x.toWord isReduced_toWord a.1
  change (spell u)⁻¹ * FreeGroup.mk x.toWord ∈ _ at e
  rw [mk_toWord] at e
  have k := (letter_power (b := a.2) e n).eq
  have t : x*spell (replicate n a)*x⁻¹ =
      spell (u ++ replicate n a ++ invRev u) := by
    rw [spell_append,spell_append]
    change _ = spell u * spell (replicate n a) * (spell u)⁻¹
    calc
      _ = spell u * (((spell u)⁻¹*x)*spell (replicate n a)) * x⁻¹ := by group
      _ = _ := by rw [k]; group
  refine ⟨_,e,r,c,?_⟩
  rw [t]
  exact toWord_mk.trans (arm_reduced r c hn).reduce_eq

end
end IU1077.Graded.Cancellation
