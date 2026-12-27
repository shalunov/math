import FSSequence
import FSBlock

/-! The actual three successive concatenations in Decoration.twist. -/
noncomputable section
namespace ToralAbC.Symbolic.Spacer
open Decoration

def sequence (n : ℕ) (a : Angle) (c l : ℕ)
    (w : Fin (Twist.blocks n a.q * c) → List Letter) : List (Frame Letter) :=
  cat fun m : Fin a.q => cat fun d : Fin (Twist.blocks n a.q) =>
    List.ofFn fun i : Fin c => framed n a l m.val d.val (w (finProdFinEquiv (d,i)))

variable {n c l : ℕ} {a : Angle}
  {w v : Fin (Twist.blocks n a.q * c) → List Letter}

theorem read_sequence : Frames.read (sequence n a c l w) = twist n a c l w := by
  simp only [sequence, Frames.read_cat, Frames.read_ofFn, read_framed, twist]

theorem sequence_sizes (hl : 2 ≤ l) (hw : ∀ i, (w i).length = a.q) :
    ∀ F ∈ sequence n a c l w, F.read.length = l * a.q ∧ F.margins = a.q := by
  apply Frames.all_cat
  intro m
  apply Frames.all_cat
  intro d F hF
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hF
  exact ⟨block_length n a hl _ _ (hw _), fresh_count⟩

def twistCore (n : ℕ) (a : Angle) (c l : ℕ)
    (w : Fin (Twist.blocks n a.q * c) → List Letter) (o L : ℕ) : List Letter :=
  Frames.core (sequence n a c l w) o L

def allowance (q l L : ℕ) := (L / (l * q) + 2) * q

theorem twist_delete (hl : 2 ≤ l) (hw : ∀ i, (w i).length = a.q) (o L : ℕ) :
    (twistCore n a c l w o L).Sublist (crop (twist n a c l w) o L) ∧
    Frames.hits (sequence n a c l w) o L ≤ L / (l * a.q) + 2 ∧
    (crop (twist n a c l w) o L).length - (twistCore n a c l w o L).length ≤
      allowance a.q l L := by
  have hs := sequence_sizes hl hw
  have hb : 0 < l * a.q := Nat.mul_pos (by omega) a.pos
  have hlen := fun F hF => (hs F hF).1
  have hmar := fun F hF => (hs F hF).2.le
  rw [← read_sequence]
  exact ⟨Frames.retained _ _ _, Frames.hits_bound hb hlen o L,
    Frames.loss_bound hb hlen hmar o L⟩

def penalty (q l L K : ℕ) : ℝ :=
  2 * (↑(allowance q l L + allowance q l K) : ℝ) / ↑(L + K)

/-- The two offsets and two lengths may differ. The count is evaluated
independently on each side of the comparison. -/
theorem twist_loss (hl : 2 ≤ l)
    (hw : ∀ i, (w i).length = a.q) (hv : ∀ i, (v i).length = a.q)
    {o L p K : ℕ} (h : o + L ≤ (twist n a c l w).length)
    (h' : p + K ≤ (twist n a c l v).length) :
    fbar (twistCore n a c l w o L) (twistCore n a c l v p K) - penalty a.q l L K ≤
      fbar (crop (twist n a c l w) o L) (crop (twist n a c l v) p K) := by
  obtain ⟨hx, _, he⟩ := twist_delete hl hw o L
  obtain ⟨hy, _, hf⟩ := twist_delete hl hv p K
  have ht := deletion_bound hx hy he hf
  rw [crop_exact h, crop_exact h'] at ht
  exact ht

end ToralAbC.Symbolic.Spacer
