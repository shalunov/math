import FSNames

/-! Coordinates after deletion of just the newly inserted spacers. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

variable {B : Type}

def bodies (fs : List (Frame B)) := (fs.map Frame.body).flatten

/-- Number of body positions strictly before offset o in the uncut frames. -/
def cursor : List (Frame B) → ℕ → ℕ
  | [], _ => 0
  | F :: fs, o => min F.body.length (o - F.pre.length) + cursor fs (o - F.read.length)

theorem cursor_zero (fs : List (Frame B)) : cursor fs 0 = 0 := by
  induction fs with
  | nil => rfl
  | cons F fs ih => simp [cursor, ih]

theorem core_zero (fs : List (Frame B)) (o : ℕ) : Frames.core fs o 0 = [] := by
  induction fs generalizing o with
  | nil => rfl
  | cons F fs ih => simp [Frames.core, Frame.core, crop, ih]

theorem body_split (F : Frame B) (fs : List (Frame B)) (o t : ℕ) :
    let x := cursor fs (o - F.read.length)
    let y := (Frames.core fs (o - F.read.length) (t - (F.read.length - o))).length
    let p := min F.body.length (o - F.pre.length) + x
    let r := (F.core o t).length + y
    crop F.body p r = F.core o t ∧ p - F.body.length = x ∧
      r - (F.body.length - p) = y := by
  intro x y p r
  have hx (h : o ≤ F.read.length) : x = 0 := by
    unfold x
    rw [Nat.sub_eq_zero_of_le h, cursor_zero]
  have hy (h : t ≤ F.read.length - o) : y = 0 := by
    unfold y
    rw [Nat.sub_eq_zero_of_le h, core_zero]
    rfl
  have hlen : F.read.length = F.pre.length + (F.body.length + F.post.length) := by
    rw [Frame.read, List.length_append, List.length_append]
  have hn : (F.core o t).length =
      min (t - (F.pre.length - o)) (F.body.length - (o - F.pre.length)) :=
    crop_length _ _ _
  refine ⟨?_, by unfold p; omega, by unfold p r; omega⟩
  by_cases h : F.body.length ≤ o - F.pre.length
  · have he : F.body.length ≤ p := by unfold p; omega
    rw [Frame.core, crop, crop, List.drop_eq_nil_of_le he, List.drop_eq_nil_of_le h]
    simp
  · have he : p = o - F.pre.length := by unfold p; omega
    rw [he, Frame.core, crop, crop, List.take_eq_take_iff, List.length_drop]
    unfold r
    omega

theorem core_interval (fs : List (Frame B)) (o t : ℕ) :
    Frames.core fs o t = crop (bodies fs) (cursor fs o) (Frames.core fs o t).length := by
  induction fs generalizing o t with
  | nil => simp [Frames.core, crop]
  | cons F fs ih =>
    obtain ⟨head, off, len⟩ := body_split F fs o t
    have he : bodies (F :: fs) = F.body ++ bodies fs := rfl
    rw [he, Frames.core, List.length_append, cursor, crop_append, head, off, len, ← ih]

theorem cursor_fit (fs : List (Frame B)) {o t : ℕ} :
    cursor fs o + (Frames.core fs o t).length ≤ (bodies fs).length := by
  by_cases hz : (Frames.core fs o t).length = 0
  · rw [hz, Nat.add_zero]
    clear hz
    induction fs generalizing o with
    | nil => exact Nat.zero_le _
    | cons F fs ih =>
      have he : bodies (F :: fs) = F.body ++ bodies fs := rfl
      rw [he, List.length_append, cursor]
      exact Nat.add_le_add (min_le_left _ _) ih
  · have hh := congrArg List.length (core_interval fs o t)
    rw [crop_length] at hh
    omega
end ToralAbC.Symbolic.Replacement
