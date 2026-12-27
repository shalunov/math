import IU1077SeedStability
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

variable {L : ℕ} (pos : 1 ≤ L)
    (cmp : ∀ x y, f x y ≤ L * d x y ∧ d x y ≤ L * f x y)

include cmp in
theorem gate (x y z : Seed) :
    ∃ u, On x u y ∧ f x u + f y z ≤ f y u + f x z ∧
      f y u + f x z ≤ f x u + f y z + 2*L := by
  apply cross_coord (fun u => f x u + f y z) (fun u => f y u + f x z)
  · rw [f0,zero_add]; exact ft _ _ _
  · rw [f0,zero_add]; exact ft _ _ _
  intro a b h
  have := small_step cmp h
  have := ft x a b
  have t := ft y b a
  rw [fs b a] at t
  omega

def slim (L) := error L + 2*L + 16

theorem lean_left {x y u z} (h : Short x y (error L) u)
    (k : f x u + f y z ≤ f y u + f x z + 2*L) :
    Short x z (slim L) u := by
  have t := f4 x y u z
  rw [fs u z] at t
  unfold Short at h ⊢
  unfold slim
  rcases le_total (f x u + f y z) (f x z + f y u) with a|a
  · rw [max_eq_right a] at t; omega
  rw [max_eq_left a] at t; omega

include pos cmp in
theorem transfer_four : seedWords.FourPoint (loss L (slim L)) := by
  intro x y z t
  obtain ⟨u,h,a,b⟩ := gate cmp x y z
  have g := stable pos cmp h
  have p := recover pos cmp (lean_left (z := z) g (by omega))
  have q := recover pos cmp (lean_left g.rev b)
  have k := dt z u t
  rw [ds u t] at k
  unfold On at h
  rw [ds u y] at h
  change d x y + d z t ≤ max (d x z + d y t) (d x t + d y z) + 2 * _
  rcases le_total (f x u + f y t) (f y u + f x t) with e|e
  · have r := recover pos cmp (lean_left (z := t) g (by omega))
    apply le_trans _ (Nat.add_le_add_right (le_max_right _ _) _)
    omega
  have r := recover pos cmp (lean_left (z := t) g.rev (by omega))
  apply le_trans _ (Nat.add_le_add_right (le_max_left _ _) _)
  omega

/-- Gromov hyperbolicity for the existing generating alphabet on the
actual index-50078 subgroup of the presented group. -/
theorem seed_hyperbolic : ∃ δ : ℕ, seedWords.FourPoint δ := by
  obtain ⟨L,h,a⟩ := comparison
  exact ⟨_,transfer_four h a⟩

theorem seed_nondegenerate :
    Infinite Seed ∧ IsMulTorsionFree Seed ∧ Kazhdan Seed ∧ Group.FG Seed ∧
    (∀ K : Subgroup Seed, K.FiniteIndex → ¬ IsCyclic K) ∧
    (∃ δ : ℕ, seedWords.FourPoint δ) := by
  refine ⟨infinite_seed,torsion_free,kernel_property,seed_fg,?_,seed_hyperbolic⟩
  intro K h c
  exact not_virtually_abelian K IsCyclic.isMulCommutative

end
end IU1077.Cap.Development.Radial
