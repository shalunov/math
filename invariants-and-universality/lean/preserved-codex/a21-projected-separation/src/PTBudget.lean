import PTPaint
import PTCollision

/-! Reassemble both kinds of pairs. Keep the two offset-independent floor
charges until after the exact turn capacity is available. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

variable {m p q T U n d t : ℕ} {a b : Fin n} {z z' : Bool}
    {A : Type} {f g : ℕ → A}
variable {l B P : ℕ}

theorem total_mass (X : Track m T) (Y : Track m U)
    (hl : 0 < l) (ht : 0 < t) (hd : 0 < d) (hh : a ≠ b ∨ z ≠ z')
    (hf : Cells 8 t a z f d) (hg : Cells 8 t b z' g d)
    (hL : 0 < span 8 (n*d) t)
    (he : ∀ i, f (X.x i / l % (d * span 8 (n*d) t)) =
      g (Y.x i / l % (d * span 8 (n*d) t))) :
    let W := l * span 8 (n*d) t
    512*m ≤ 67*(T+U) + 128*l + 9*W + 512*W*(T/(W*d) + U/(W*d) + 3) := by
  intro W
  let same := fun i => stamp hd a z (X.x i / W) = stamp hd b z' (Y.x i / W)
  have h1 := unequal_mass X Y hl ht hd hf hg hL (univ.filter (fun i => ¬same i))
    (fun _ h => (mem_filter.mp h).2) he
  have h2 := collision_mass X Y (Nat.mul_pos hl hL) hd hh (univ.filter same)
    (fun _ h => (mem_filter.mp h).2)
  have hm := card_filter_add_card_filter_not same (s := univ)
  rw [card_univ,Fintype.card_fin] at hm
  rw [Nat.mul_assoc 512 W]
  unfold W at *
  omega

theorem one_sixth (hl : l ≤ B) (hP : 4096*B ≤ P) (hS : 256*B ≤ T+U)
    (hm : 512*m ≤ 67*(T+U) + 128*l + 9*B + 512*B*(T/P + U/P + 3)) :
    6*m ≤ T+U := by
  have h := Nat.mul_le_mul_right (T/P + U/P) hP
  rw [Nat.mul_assoc 4096, Nat.mul_add P, Nat.mul_comm P (T/P), Nat.mul_comm P (U/P)] at h
  have hx := Nat.div_mul_le_self T P
  have hy := Nat.div_mul_le_self U P
  rw [Nat.mul_assoc 512 B, Nat.mul_add B (T/P + U/P)] at hm
  omega

theorem two_thirds {H : ℕ} (hp : 0 < H) (hm : 6*m ≤ H) :
    (2/3 : ℝ) ≤ 1 - 2*(m : ℝ)/H := by
  have h : 6*(m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hm
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith
end ToralAbC.Symbolic.DepthTwo
