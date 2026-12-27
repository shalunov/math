import FSCrop

/-! Cropping consecutive frames, propagating the unused offset and remaining
length to the next frame. A hit counts a nonempty intersection, not a boundary. -/
noncomputable section
namespace ToralAbC.Symbolic.Spacer
namespace Frames
open Decoration
variable {α : Type}

def read (fs : List (Frame α)) := (fs.map Frame.read).flatten

theorem read_cons (F : Frame α) (fs : List (Frame α)) :
    read (F :: fs) = F.read ++ read fs := rfl

def core : List (Frame α) → ℕ → ℕ → List α
  | [], _, _ => []
  | F :: fs, o, L => F.core o L ++ core fs (o - F.read.length) (L - (F.read.length - o))

def hits : List (Frame α) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | F :: fs, o, L =>
      (if (crop F.read o L).length = 0 then 0 else 1) +
        hits fs (o - F.read.length) (L - (F.read.length - o))

theorem retained (fs : List (Frame α)) (o L : ℕ) :
    (core fs o L).Sublist (crop (read fs) o L) := by
  induction fs generalizing o L with
  | nil => exact List.nil_sublist _
  | cons F fs ih =>
    rw [core, read_cons, crop_append]
    exact (F.retained o L).append (ih _ _)

theorem margin_loss {fs : List (Frame α)} {q : ℕ}
    (h : ∀ F ∈ fs, F.margins ≤ q) (o L : ℕ) :
    (crop (read fs) o L).length - (core fs o L).length ≤ hits fs o L * q := by
  induction fs generalizing o L with
  | nil => simp [read, crop, core, hits]
  | cons F fs ih =>
    have hf := (F.removed_le o L).trans (h F (List.mem_cons_self ..))
    have ht := ih (fun G hg => h G (List.mem_cons_of_mem F hg))
      (o - F.read.length) (L - (F.read.length - o))
    rw [read_cons, crop_append, core, hits, List.length_append, List.length_append, Nat.add_mul]
    split
    · rw [Nat.zero_mul]
      omega
    · rw [Nat.one_mul]
      omega

theorem hits_zero (fs : List (Frame α)) (o : ℕ) : hits fs o 0 = 0 := by
  induction fs generalizing o with
  | nil => rfl
  | cons F fs ih => simp [hits, crop, ih]

/-- After the first block the cut is aligned on the left. For an aligned
cut there is at most one extra hit beyond the full blocks. -/
theorem hits_mul {fs : List (Frame α)} {B : ℕ} (hb : 0 < B)
    (h : ∀ F ∈ fs, F.read.length = B) (o L : ℕ) :
    hits fs o L * B ≤ L + 2 * B ∧ (o = 0 → hits fs o L * B ≤ L + B) := by
  induction fs generalizing o L with
  | nil => simp [hits]
  | cons F fs ih =>
    have hf := h F (List.mem_cons_self ..)
    have ht := ih (fun G hg => h G (List.mem_cons_of_mem F hg))
    by_cases hL : L = 0
    · subst L
      simp [hits_zero]
    rw [hits, crop_length, hf]
    by_cases ho : B ≤ o
    · rw [ite_eq_left (by omega), zero_add, Nat.sub_eq_zero_of_le ho, Nat.sub_zero]
      exact ⟨(ht (o - B) L).1, fun he => by omega⟩
    rw [ite_eq_right (by omega), Nat.sub_eq_zero_of_le (by omega : o ≤ B), Nat.add_mul, Nat.one_mul]
    by_cases hl : L ≤ B - o
    · rw [Nat.sub_eq_zero_of_le hl, hits_zero, zero_mul]
      omega
    have ha := (ht 0 (L - (B - o))).2 rfl
    omega

theorem hits_bound {fs : List (Frame α)} {B : ℕ} (hb : 0 < B)
    (h : ∀ F ∈ fs, F.read.length = B) (o L : ℕ) :
    hits fs o L ≤ L / B + 2 := by
  have hmul := (hits_mul hb h o L).1
  rw [← Nat.sub_le_iff_le_add, Nat.le_div_iff_mul_le hb, Nat.sub_mul]
  omega

theorem loss_bound {fs : List (Frame α)} {B q : ℕ} (hb : 0 < B)
    (h : ∀ F ∈ fs, F.read.length = B) (hq : ∀ F ∈ fs, F.margins ≤ q) (o L : ℕ) :
    (crop (read fs) o L).length - (core fs o L).length ≤ (L / B + 2) * q :=
  (margin_loss hq o L).trans (Nat.mul_le_mul_right _ (hits_bound hb h o L))

theorem read_cat {N : ℕ} (f : Fin N → List (Frame α)) :
    read (cat f) = cat fun i => read (f i) := by
  induction N with
  | zero => simp [cat, read]
  | succ N ih =>
    have ht := ih fun i => f i.succ
    unfold read cat at ht ⊢
    rw [List.ofFn_succ, List.ofFn_succ (f := fun i => ((f i).map Frame.read).flatten),
      List.flatten_cons, List.flatten_cons, List.map_append, List.flatten_append, ht]

theorem read_ofFn {N : ℕ} (f : Fin N → Frame α) :
    read (List.ofFn f) = cat fun i => (f i).read := by
  simp [read, cat, List.map_ofFn, Function.comp_def]

theorem all_cat {N : ℕ} {f : Fin N → List (Frame α)} {P : Frame α → Prop}
    (h : ∀ i, ∀ F ∈ f i, P F) : ∀ F ∈ cat f, P F := by
  intro F hF
  obtain ⟨w, hw, hFw⟩ := List.mem_flatten.mp hF
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact h i F hFw

end Frames
end ToralAbC.Symbolic.Spacer
