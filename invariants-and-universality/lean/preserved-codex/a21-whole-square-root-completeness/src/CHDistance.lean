import CHRate

/-! Pass the index estimate to genuine increasing list matches. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

variable {α : Type} {s N t D m : ℕ} {u v : List α}

def track {b m : ℕ} (f : Fin (m+1) ↪o Fin b) (i : ℕ) :=
  (f ⟨min i m,by omega⟩).val

theorem track_mono {b m : ℕ} (f : Fin (m+1) ↪o Fin b) :
    StrictMonoOn (track f) (Set.Iic m) := by
  intro i hi j hj h
  change i ≤ m at hi
  change j ≤ m at hj
  apply Fin.lt_def.mp
  apply f.strictMono
  exact Fin.lt_def.mpr (by simp only [min_eq_left hi,min_eq_left hj]; exact h)

theorem strict_cost (hs : 8 ≤ s) (ht : 0 < t)
    (hu : u.length = D * span s N t) (hv : v.length = D * span s N t)
    (r q : ℕ → Fin N)
    (test : ∀ (i : Fin u.length) (j : Fin v.length), u.get i = v.get j →
      stream s t r i.val = stream s t q j.val ∧ r (i.val/span s N t) ≠ q (j.val/span s N t))
    (M : Match u v m) :
    s*m ≤ 2*(u.length+v.length) := by
  cases m with
  | zero => simp
  | succ m =>
    have hp : 0 < span s N t := Nat.mul_pos (pow_pos (by omega) _) ht
    have h := interval hs ht r q (track M.left) (track M.right) m
      (track_mono _) (track_mono _)
      (fun i _ => (test _ _ (M.letters ⟨min i m,by omega⟩)).1)
      (fun i _ => (test _ _ (M.letters ⟨min i m,by omega⟩)).2)
    have hx : track M.left m < D * span s N t := (M.left _).isLt.trans_eq hu
    have hy : track M.right m < D * span s N t := (M.right _).isLt.trans_eq hv
    have h₁ := (Nat.div_lt_iff_lt_mul hp).mpr hx
    have h₂ := (Nat.div_lt_iff_lt_mul hp).mpr hy
    have hb := Nat.mul_le_mul_left (span s N t)
      (show track M.left m / span s N t + track M.right m / span s N t + 1 ≤ D+D by omega)
    rw [Nat.mul_add _ D D,mul_comm (span s N t) D] at hb
    omega

theorem strict_distance (hs : 8 ≤ s) (ht : 0 < t) (hD : 0 < D)
    (hu : u.length = D * span s N t) (hv : v.length = D * span s N t)
    (r q : ℕ → Fin N)
    (test : ∀ (i : Fin u.length) (j : Fin v.length), u.get i = v.get j →
      stream s t r i.val = stream s t q j.val ∧ r (i.val/span s N t) ≠ q (j.val/span s N t)) :
    1 - 4 / (s : ℝ) ≤ fbar u v := by
  obtain ⟨M⟩ := attained u v
  have h := strict_cost hs ht hu hv r q test M
  have hp : 0 < u.length + v.length := Nat.add_pos_left (by rw [hu,span]; positivity) _
  rw [fbar_eq hp]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (s:ℝ) * best u v ≤ 2 * ↑(u.length + v.length) := by exact_mod_cast h
  linarith

end ToralAbC.Nested.Channel
