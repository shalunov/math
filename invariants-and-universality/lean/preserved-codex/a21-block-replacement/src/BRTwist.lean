import BRPhysical
import BRReplace

/-! Independent cuts of two twists. The local separation assumption talks
only about old-word substrings whose two supplied labels differ. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

open Decoration
variable {A : Type} {n c l R o t p u : ℕ} {a : Angle} {α : ℝ}

namespace Input
variable (X Y : Input n a c)

def preword (lab : Fin (Twist.blocks n a.q * c) → A) (l o t : ℕ) :=
  (X.complete l o t).map (fun z => lab (sourceIndex z))

def packet (l o t : ℕ) := crop (twist n a c l X.w) o t

theorem survives (hl : 2 ≤ l) (o t : ℕ) :
    (X.middle l o t).Sublist (X.packet l o t) ∧
    (X.packet l o t).length - (X.middle l o t).length ≤ allowance a.q l t + 2 * a.q := by
  obtain ⟨hs, _, he⟩ := twist_delete (n := n) (a := a) (c := c) hl X.len o t
  obtain ⟨hsub, cost⟩ := X.middle_cost l o t
  refine ⟨hsub.trans hs, ?_⟩
  change (X.packet l o t).length - (X.core l o t).length ≤ _ at he
  omega

theorem substantial (hl : 2 ≤ l) (h : o + t ≤ (twist n a c l X.w).length)
    (ht : allowance a.q l t + 2 * a.q ≤ t) : 0 < (X.complete l o t).length := by
  apply X.full_present
  have he := (twist_delete (n := n) (a := a) (c := c) hl X.len o t).2.2
  rw [crop_exact h] at he
  unfold core
  omega

variable {X Y} {x y : Fin (Twist.blocks n a.q * c) → A}

def Local (X Y : Input n a c) (x y : Fin (Twist.blocks n a.q * c) → A)
    (R : ℕ) (α : ℝ) : Prop :=
  ∀ i j, x i ≠ y j → Apart a.q R α (X.w i) (Y.w j)

theorem middle_replace (hR : 2 ≤ R) (hα : 0 < α) (hα' : α < 1 / 7)
    (sep : Local X Y x y R α) (l o t p u : ℕ) :
    α * fbar (X.preword x l o t) (Y.preword y l p u) - 1 / R <
    fbar (X.middle l o t) (Y.middle l p u) := by
  unfold preword middle
  apply replace_blocks a.pos hR hα hα'
  intro i _ j _ hne
  exact sep (sourceIndex i) (sourceIndex j) hne

/-- Transfer into the existing twistCore metric, losing fewer than two
incomplete old blocks per side. The denominator is the combined core length. -/
theorem core_replace (hR : 2 ≤ R) (hα : 0 < α) (hα' : α < 1 / 7)
    (sep : Local X Y x y R α) (l o t p u : ℕ) :
    α * fbar (X.preword x l o t) (Y.preword y l p u) - 1 / R -
      8 * a.q / ↑((X.core l o t).length + (Y.core l p u).length) <
    fbar (X.core l o t) (Y.core l p u) := by
  obtain ⟨hs, hc⟩ := X.middle_cost l o t
  obtain ⟨ht, hd⟩ := Y.middle_cost l p u
  have h := deletion_bound hs ht hc.le hd.le
  rw [show 2 * (↑(2 * a.q + 2 * a.q) : ℝ) = 8 * a.q by push_cast; ring] at h
  exact lt_of_lt_of_le (sub_lt_sub_right (middle_replace hR hα hα' sep l o t p u) _) h

/-- A single deletion from the original packets pays both the fresh
spacers and the partial old occurrences, using the original denominator. -/
theorem twist_replace (hl : 2 ≤ l) (hR : 2 ≤ R) (hα : 0 < α) (hα' : α < 1 / 7)
    (sep : Local X Y x y R α)
    (h : o + t ≤ (twist n a c l X.w).length) (h' : p + u ≤ (twist n a c l Y.w).length) :
    α * fbar (X.preword x l o t) (Y.preword y l p u) - 1 / R -
      (penalty a.q l t u + 8 * a.q / ↑(t + u)) <
    fbar (X.packet l o t) (Y.packet l p u) := by
  obtain ⟨hs, hc⟩ := X.survives hl o t
  obtain ⟨ht, hd⟩ := Y.survives hl p u
  have hb := deletion_bound hs ht hc hd
  have hn : (X.packet l o t).length = t := crop_exact h
  have hn' : (Y.packet l p u).length = u := crop_exact h'
  rw [hn, hn'] at hb
  have he : 2 * (↑(allowance a.q l t + 2 * a.q + (allowance a.q l u + 2 * a.q)) : ℝ)
      / ↑(t + u) = penalty a.q l t u + 8 * a.q / ↑(t + u) := by
    unfold penalty
    rw [← add_div]
    congr 1
    push_cast
    ring
  rw [he] at hb
  exact lt_of_lt_of_le (sub_lt_sub_right (middle_replace hR hα hα' sep l o t p u) _) hb

end Input
end ToralAbC.Symbolic.Replacement
