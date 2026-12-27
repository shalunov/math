import IU881GridSectors
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus

variable {J : N M → FC M} {r s : Nat}

theorem image_packing (u : r < m) (v : s < m) (e : r ≠ s)
    (h : Coded J) (k : N M) :
    let p := shearPerm k u v e
    imageMass p J r s 0 + imageMass p J r s 1 + imageMass p J r s 2 +
      imageMass p J r s 3 + imageMass p J r s 4 ≤ spectralMass m k J := by
  let p := shearPerm k u v e
  have g := imageC p h r s
  have w := (((g 0).add (g 1)).add (g 2)).add (g 3)
  change totalMass m k (imageWeight p J r s 0) + totalMass m k (imageWeight p J r s 1) +
    totalMass m k (imageWeight p J r s 2) + totalMass m k (imageWeight p J r s 3) +
    totalMass m k (imageWeight p J r s 4) ≤ _
  rw [← total_add (g 0) (g 1),← total_add ((g 0).add (g 1)) (g 2),
    ← total_add (((g 0).add (g 1)).add (g 2)) (g 3),← total_add w (g 4)]
  apply total_mono (w.add (g 4)) (awakeC h m)
  intro a t
  have d : ∀ i j : Nat, i < j → j ≤ 4 → ¬ (across p J r s i a ∧ across p J r s j a) :=
    fun _ _ => exclusive u v e t
  have z : ∀ i, across p J r s i a → a ≠ origin M m := fun i => across_awake u v e i
  have h₀ := d 0 1 (by decide) (by decide)
  have h₁ := d 0 2 (by decide) (by decide)
  have h₂ := d 0 3 (by decide) (by decide)
  have h₃ := d 0 4 (by decide) (by decide)
  have h₄ := d 1 2 (by decide) (by decide)
  have h₅ := d 1 3 (by decide) (by decide)
  have h₆ := d 1 4 (by decide) (by decide)
  have h₇ := d 2 3 (by decide) (by decide)
  have h₈ := d 2 4 (by decide) (by decide)
  have h₉ := d 3 4 (by decide) (by decide)
  have := z 0
  have := z 1
  have := z 2
  have := z 3
  have := z 4
  have := sq_nonnegative (J a)
  unfold imageWeight awake
  grind only

def shearCost (M : Model.{u}) :=
  72*(iterCost M 0 + iterCost M 3 + iterCost M 6 + iterCost M 9 + iterCost M 12)

theorem shearCost_nonneg (M : Model.{u}) : 0 ≤ shearCost M := by
  have := iter_nonneg M 0
  have := iter_nonneg M 3
  have := iter_nonneg M 6
  have := iter_nonneg M 9
  have := iter_nonneg M 12
  unfold shearCost; grind only

theorem charge_even (p : GPerm m k) (h : Coded J) (r s n : Nat) :
    8 * sectorMass m k r s J ≤
      9 * imageMass p J r s n + 72 * (iterCost M (3*n) * variation (p.turn 2) J) := by
  have z := variation_iter (p.turn 2) h (3*n)
  have t : variation ((p.turn 2).turn (3*n)) J = variation (p.turn (6*n)) J := by
    unfold variation
    rw [show 6*n = 2*(3*n) by omega,show (fun i => J (((p.turn 2).turn (3*n)).run i)) =
      (fun i => J ((p.turn (2*(3*n))).run i)) from funext fun i => congrArg J (turn_twice _ _ _)]
  rw [t] at z
  have := sector_charge p h r s n
  grind only

theorem packed (u : r < m) (v : s < m) (e : r ≠ s) (h : Coded J) (k : N M) :
    40 * sectorMass m k r s J ≤ 9 * spectralMass m k J +
      shearCost M * variation ((shearPerm k u v e).turn 2) J := by
  let p := shearPerm k u v e
  have c := charge_even p h r s
  have h₀ := c 0
  have h₁ := c 1
  have h₂ := c 2
  have h₃ := c 3
  have h₄ := c 4
  have t : imageMass p J r s 0 + imageMass p J r s 1 + imageMass p J r s 2 +
      imageMass p J r s 3 + imageMass p J r s 4 ≤ spectralMass m k J := image_packing u v e h k
  change _ ≤ _ + shearCost M * variation (p.turn 2) J
  unfold shearCost
  simp only [Nat.reduceMul] at h₀ h₁ h₂ h₃ h₄
  grind only
end IU881.Freeze.Block.Fourier
