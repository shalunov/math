import CHPeriodic

/-! Physical alignment at an arbitrary complete block and the exact
number of surviving copies prior to the selected interval. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

theorem cursor_aligned {A : Type} {q l : ℕ} (hl : 2 ≤ l) (hq : 0 < q)
    (fs : List (Spacer.Frame A))
    (hs : ∀ f ∈ fs, f.read.length = l*q ∧ f.margins = q)
    (m : ℕ) (h : m*(l*q) ≤ (Frames.read fs).length) :
    Replacement.cursor fs (m*(l*q)) = m*(l-1)*q := by
  induction m generalizing fs with
  | zero => simp only [zero_mul,Replacement.cursor_zero]
  | succ m ih =>
    cases fs with
    | nil =>
      have ht : 0 < (m+1)*(l*q) := by positivity
      exact False.elim (ht.not_ge h)
    | cons f fs =>
      obtain ⟨he,hm⟩ := hs f (by simp)
      have hf : f.read.length = f.pre.length + (f.body.length + f.post.length) := by
        rw [Spacer.Frame.read,List.length_append,List.length_append]
      have hb : f.body.length = (l-1)*q := by
        unfold Spacer.Frame.margins at hm
        rw [Nat.sub_mul,one_mul]
        omega
      rw [Nat.succ_mul,Frames.read_cons,List.length_append,he] at h
      have hh := ih fs (fun g hg => hs g (List.mem_cons_of_mem _ hg)) (by omega)
      rw [Replacement.cursor,Nat.succ_mul,he,Nat.add_sub_cancel_right,hh,
        min_eq_left (by omega),hb,Nat.succ_mul,Nat.add_mul,add_comm]

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

theorem aligned_start (X : Replacement.Input n a B.c.val) {l m : ℕ} (hl : 2 ≤ l)
    (h : m*(l*a.q) ≤ (Decoration.twist n a B.c.val l X.w).length) :
    B.startAt X l (m*(l*a.q)) = m*(l-1) := by
  rw [← read_sequence] at h
  have he := cursor_aligned hl a.pos _ (sequence_sizes hl X.len) m h
  rw [startAt,Replacement.Input.offset,he,Replacement.jump,Nat.mul_mod_left,
    ite_eq_left rfl,Nat.mul_div_cancel _ a.pos]

theorem upper_complete (X : Replacement.Input n a B.c.val) {l o W : ℕ} (hl : 2 ≤ l)
    (j : B.Out) (i : B.Ix) : (B.cutProjection j i X l o (W*a.q)).length ≤ W := by
  have h := (X.survives hl o (W*a.q)).1.length_le
  rw [Replacement.Input.middle,Replacement.Bank.length,Replacement.Input.packet,crop_length] at h
  unfold cutProjection Replacement.Input.preword
  rw [List.length_map]
  exact Nat.le_of_mul_le_mul_right (h.trans (min_le_left _ _)) a.pos

end Bank

theorem edge_pass {H G r x : ℕ} (hh : H ≤ G)
    (hl : r*G+(G-H) ≤ x) (hu : x < r*G+(G-H)+2*H) : ¬ interior H G x := by
  by_cases h : x < r*G+G
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show r*G ≤ x by omega)
    rw [interior,hi,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega : i < G)]
    omega
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show (r+1)*G ≤ x by rw [Nat.succ_mul]; omega)
    have h' : i < G := by rw [Nat.succ_mul] at hi; omega
    rw [interior,hi,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt h']
    rw [Nat.succ_mul] at hi
    omega

end ToralAbC.Nested.Channel
