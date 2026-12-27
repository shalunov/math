import SWStage

/-! Realization on the synchronized numerical scales. The chosen number of
code positions suffices even for binary digits. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

def digitCode {b B L : ℕ} (h : B ≤ b^L) : Fin B ↪ (Fin L → Fin b) :=
  (Fin.castLEEmb h).trans finFunctionFinEquiv.symm.toEmbedding

theorem size_ge (n : ℕ) : 2 ≤ Scale.size n := by
  rw [Scale.size_half]
  exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)

def slots (n : ℕ) : Pos :=
  ⟨4*Scale.E (n+1),by have := Scale.E_three (n+1); omega⟩

def scheduled {n r u : ℕ} (a : Angle) (s : Pos) (hs : s.val = Scale.rows n r)
    (h : u = r ∨ u = r+1) (J₀ : Pos) : Stage n a s :=
  have hd : s.val ∣ Scale.rows (n+1) u := hs.symm ▸ Scale.rows_dvd (by omega : r ≤ u)
  have hp : 0 < Scale.rows (n+1) u :=
    pow_pos (lt_of_lt_of_le (by decide) (size_ge _)) _
  { r := r
    u := u
    step := h
    b := Scale.size n
    B := Scale.size (n+1)
    hb := size_ge n
    hB := size_ge (n+1)
    evenB := even_iff_two_dvd.mpr ⟨_,Scale.size_half _⟩
    ratio := ⟨Scale.rows (n+1) u / s.val, Nat.div_pos (Nat.le_of_dvd hp hd) s.property⟩
    oldEq := hs
    newEq := Nat.mul_div_cancel' hd
    J₀ := J₀
    p := Scale.p (n+1)
    hp := Scale.p_large _
    L := slots n
    digit := digitCode (Nat.pow_le_pow_left (size_ge n) (slots n).val) }

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

theorem row_counts : S.old.Counts ∧ S.nextRows.Counts := ⟨S.old.counts,S.nextRows.counts⟩

variable {r u : ℕ} (a : Angle) (hs : s.val = Scale.rows n r) (h : u = r ∨ u = r+1) (J₀ : Pos)

theorem actual_rows : s.val * (scheduled a s hs h J₀).ratio.val = Scale.rows (n+1) u :=
  (scheduled a s hs h J₀).newEq

theorem actual_old (x : Fin s.val) :
    (scheduled a s hs h J₀).old.code x = (numerical n r).code (finCongr hs x) := rfl

theorem actual_new (x : (scheduled a s hs h J₀).Row) :
    (scheduled a s hs h J₀).nextRows.code x =
      (numerical (n+1) u).code (finCongr (actual_rows a hs h J₀) x) := rfl

end Stage
end ToralAbC.Nested.Scheduled
