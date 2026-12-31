import Directed.CubeWave
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {c : Coins m}
open Weight
open Wave
variable {A₁ A₂ B₁ B₂ : Weight c} {U₁ V₁ W₁ : Wave c}

def band (A : Weight c) (i : N M) : Wave c := ⟨A.proj i,A.proj (S i)⟩

def loss (A B : Weight c) (i : N M) := ((band A i).plusW (band B i).swap).sq

def diff (A B : Weight c) := norm c A.val B.val

theorem diff_eq (A B : Weight c) :
    2*inner A B + diff A B = inner A A + inner B B := by
  have h := norm_eq c A.read B.read
  change (inner A B + inner B A) + diff A B = inner A A + inner B B at h
  rw [Weight.sym B A] at h
  grind only

theorem small_big (A B : Weight c) (i : N M) :
    inner (A.proj i) (B.proj (S i)) = inner (A.proj (S i)) (B.proj (S i)) := by
  rw [nested _ _ (le_of_lt (next i)),nested _ _ (refl _)]

theorem band_sq (A : Weight c) (i : N M) :
    (band A i).sq + inner (A.proj (S i)) (A.proj (S i)) =
      inner (A.proj i) (A.proj i) := by
  have h := diff_eq (A.proj i) (A.proj (S i))
  rw [small_big] at h
  change diff (A.proj i) (A.proj (S i)) + _ = _
  grind only

theorem band_cross (A B : Weight c) (i : N M) :
    cross (band A i) (band B i).swap + inner (A.proj i) (B.proj i) =
      cross (band A i) (band B i) + inner (A.proj (S i)) (B.proj (S i)) := by
  simp only [Wave.cross,swap,band]
  rw [small_big,Weight.sym (A.proj (S i)) (B.proj i),small_big,Weight.sym (B.proj (S i))]
  grind only

theorem loss_drop (A B : Weight c) (i : N M) :
    loss A B i + diff (A.proj (S i)) (B.proj (S i)) = diff (A.proj i) (B.proj i) := by
  have h₁ := diff_eq (A.proj i) (B.proj i)
  have h₂ := diff_eq (A.proj (S i)) (B.proj (S i))
  have h₃ := band_sq A i
  have h₄ := band_sq B i
  have h₅ := band_cross A B i
  have h₆ := sq_sub (band A i) (band B i)
  unfold loss
  grind only

theorem diff_start (A B : Weight c) :
    diff (A.proj 0) (B.proj 0) = m*m*diff A B := by
  change norm c (back c A.val 0) (back c B.val 0) = _
  rw [back_start,back_start]
  exact norm_scale c m A.read B.read

theorem band_energy (A B : Weight c) (i : N M) :
    7*(band A i).sq + 8*cross (band A i) (band B i).swap ≤
      8*cross (band A i) (band B i) + 16*loss A B i := by
  have t := young_bound (band A i) (band B i) 3 4
  have u := sq_sub (band A i) (band B i)
  unfold loss
  apply pad _ _ _ t
  grind only

end PrefixGap

end Directed
