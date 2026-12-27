import BRTwist

/-! Actual Rule.name application, with the old separation still explicit.
Taking the label to be (history,row) distinguishes identities. A supplied
quotient label works under its own local old-span hypothesis. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

open Decoration Rule

variable {A : Type} (e : Tolerances) (n : ℕ)

def actual (w : Word Bits (n+1)) (j : Row e (n+1)) : Input n (angle e n) (columns e n) :=
  ⟨inputs e n w j, input_lengths e n w j⟩

def labels (g : Word Bits n → Row e n → A) (w : Word Bits (n+1)) (j : Row e (n+1))
    (i : Position e n) := g (prev w) (old e n w j i)

def projected (g : Word Bits n → Row e n → A) (w : Word Bits (n+1)) (j : Row e (n+1))
    (o t : ℕ) :=
  (actual e n w j).preword (labels e n g w j) (ell e n) o t

def OldApart (g : Word Bits n → Row e n → A) (w v : Word Bits (n+1))
    (j k : Row e (n+1)) (R : ℕ) (α : ℝ) : Prop :=
  ∀ i i' : Position e n, g (prev w) (old e n w j i) ≠ g (prev v) (old e n v k i') →
    Apart (angle e n).q R α (name e true n (prev w) (old e n w j i))
      (name e true n (prev v) (old e n v k i'))

theorem actual_packet (w : Word Bits (n+1)) (j : Row e (n+1)) (o t : ℕ) :
    (actual e n w j).packet (ell e n) o t = crop (name e true (n+1) w j) o t := by
  rw [stage_twist]
  rfl

theorem actual_size (w : Word Bits (n+1)) (j : Row e (n+1)) :
    (twist n (angle e n) (columns e n) (ell e n) (actual e n w j).w).length =
      (angle e (n+1)).q := by
  change (twist n (angle e n) (columns e n) (ell e n) (inputs e n w j)).length = _
  rw [← stage_twist, name_length, real_length]

theorem actual_middle (w : Word Bits (n+1)) (j : Row e (n+1)) (o t : ℕ) :
    ((actual e n w j).middle (ell e n) o t).Sublist (stageCore e n w j o t) ∧
    (stageCore e n w j o t).length - ((actual e n w j).middle (ell e n) o t).length <
      2 * (angle e n).q := (actual e n w j).middle_cost (ell e n) o t

variable (g : Word Bits n → Row e n → A) (w v : Word Bits (n+1)) (j k : Row e (n+1))
  {o t p u R : ℕ} {α : ℝ}

theorem projected_positive (h : o + t ≤ (angle e (n+1)).q)
    (ht : allowance (angle e n).q (ell e n) t + 2 * (angle e n).q ≤ t) :
    0 < (projected e n g w j o t).length := by
  unfold projected Input.preword
  rw [List.length_map]
  exact (actual e n w j).substantial (ell_two n e) (by rwa [actual_size]) ht

/-- The compositional route through the frozen FSNames estimate. -/
theorem via_cores (hR : 2 ≤ R) (hα : 0 < α) (hα' : α < 1 / 7)
    (sep : OldApart e n g w v j k R α) (h : o + t ≤ (angle e (n+1)).q)
    (h' : p + u ≤ (angle e (n+1)).q) (hs : 0 < t + u) :
    α * fbar (projected e n g w j o t) (projected e n g v k p u) - 1 / R -
      8 * (angle e n).q / ↑((stageCore e n w j o t).length + (stageCore e n v k p u).length) -
      (2 / (ell e n : ℝ) + 8 * (angle e n).q / ↑(t + u)) <
    fbar (crop (name e true (n+1) w j) o t) (crop (name e true (n+1) v k) p u) := by
  have hloc : Input.Local (actual e n w j) (actual e n v k)
      (labels e n g w j) (labels e n g v k) R α := sep
  exact lt_of_lt_of_le (sub_lt_sub_right
    (Input.core_replace hR hα hα' hloc (ell e n) o t p u) _)
    (name_loss_real e n w v j k h h' hs)

/-- The one-deletion route saves the smaller core denominator.
Both projected lists have at least one full occurrence under the stated
integer size tests. No separation of the projected lists is concluded. -/
theorem name_replacement (hR : 2 ≤ R) (hα : 0 < α) (hα' : α < 1 / 7)
    (sep : OldApart e n g w v j k R α) (h : o + t ≤ (angle e (n+1)).q)
    (h' : p + u ≤ (angle e (n+1)).q)
    (ht : allowance (angle e n).q (ell e n) t + 2 * (angle e n).q ≤ t)
    (hu : allowance (angle e n).q (ell e n) u + 2 * (angle e n).q ≤ u) :
    0 < (projected e n g w j o t).length ∧ 0 < (projected e n g v k p u).length ∧
    α * fbar (projected e n g w j o t) (projected e n g v k p u) - 1 / R -
      (2 / (ell e n : ℝ) + 16 * (angle e n).q / ↑(t + u)) <
    fbar (crop (name e true (n+1) w j) o t) (crop (name e true (n+1) v k) p u) := by
  refine ⟨projected_positive e n g w j h ht, projected_positive e n g v k h' hu, ?_⟩
  have hloc : Input.Local (actual e n w j) (actual e n v k)
      (labels e n g w j) (labels e n g v k) R α := sep
  have hp := Input.twist_replace (o := o) (t := t) (p := p) (u := u)
    (ell_two n e) hR hα hα' hloc (by rwa [actual_size]) (by rwa [actual_size])
  rw [actual_packet, actual_packet] at hp
  have hs : 0 < t + u := by
    have := (angle e n).pos
    omega
  have hℓ : 0 < ell e n := lt_of_lt_of_le (by decide) (ell_two n e)
  refine lt_of_le_of_lt (sub_le_sub_left ?_ _) hp
  have hb := penalty_bound (angle e n).q hℓ hs
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]
end ToralAbC.Symbolic.Replacement
