import BRBodies
import BRTrim

/-! Bookkeeping of actual occurrences, before any choice of labels.
A turn, stripe, column and copy specify an occurrence even if many
occurrences have the same old symbol or the same quotient label. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

open Decoration
variable {I B : Type} {n c l q : ℕ} {a : Angle}

theorem flat_cat {N : ℕ} (g : I → List B) (f : Fin N → List I) :
    ((cat f).map g).flatten = cat (fun i => ((f i).map g).flatten) := by
  simp only [cat, List.map_flatten, List.map_ofFn, List.flatten_flatten, Function.comp_def]

theorem run_cat {N : ℕ} (X : Bank I B q) (f : Fin N → List I) :
    X.run (cat f) = cat fun i => X.run (f i) := flat_cat X.word f

theorem bodies_cat {N : ℕ} (f : Fin N → List (Frame B)) :
    bodies (cat f) = cat fun i => bodies (f i) := flat_cat Frame.body f

theorem bodies_ofFn {N : ℕ} (f : Fin N → Frame B) :
    bodies (List.ofFn f) = cat fun i => (f i).body := by
  simp only [bodies, List.map_ofFn, cat, Function.comp_def]

abbrev Occ (n q c l : ℕ) :=
  Fin q × Fin (Twist.blocks n q) × Fin c × Fin (l - 1)

def roster (n q c l : ℕ) : List (Occ n q c l) :=
  cat fun m : Fin q => cat fun d : Fin (Twist.blocks n q) =>
    cat fun i : Fin c => List.ofFn fun r : Fin (l - 1) => (m,d,i,r)

def sourceIndex (z : Occ n q c l) : Fin (Twist.blocks n q * c) :=
  finProdFinEquiv (z.2.1, z.2.2.1)

structure Input (n : ℕ) (a : Angle) (c : ℕ) where
  w : Fin (Twist.blocks n a.q * c) → List Letter
  len : ∀ i, (w i).length = a.q

namespace Input
variable (X : Input n a c)

def bank (l : ℕ) : Bank (Occ n a.q c l) Letter a.q :=
  ⟨fun z => X.w (sourceIndex z), fun _ => X.len _⟩

theorem copies (l : ℕ) (m : Fin a.q) (d : Fin (Twist.blocks n a.q)) (i : Fin c) :
    (X.bank l).run (List.ofFn fun r : Fin (l-1) => (m,d,i,r)) =
      repeatWord (l-1) (X.w (finProdFinEquiv (d,i))) := by
  unfold Bank.run
  rw [List.map_ofFn]
  change (List.ofFn (fun _ : Fin (l - 1) => X.w (finProdFinEquiv (d,i)))).flatten = _
  rw [List.ofFn_const]
  rfl

/-- The exact m,d,i,r order of the surviving complete list, prior to a crop. -/
theorem physical (l : ℕ) :
    (X.bank l).run (roster n a.q c l) = bodies (sequence n a c l X.w) := by
  simp only [roster, run_cat, X.copies, Spacer.sequence, bodies_cat, bodies_ofFn]
  rfl

def offset (l o : ℕ) := cursor (sequence n a c l X.w) o
def core (l o t : ℕ) := twistCore n a c l X.w o t

theorem core_eq (l o t : ℕ) :
    X.core l o t = crop ((X.bank l).run (roster n a.q c l)) (X.offset l o)
      (X.core l o t).length := by
  rw [X.physical]
  exact core_interval _ _ _

def complete (l o t : ℕ) : List (Occ n a.q c l) :=
  trim (roster n a.q c l) a.q (X.offset l o) (X.core l o t).length

def middle (l o t : ℕ) := (X.bank l).run (X.complete l o t)

theorem middle_eq (l o t : ℕ) :
    X.middle l o t = crop (X.core l o t) (skip a.q (X.offset l o))
      (full a.q (X.offset l o) (X.core l o t).length * a.q) := by
  unfold middle complete
  rw [run_trim _ a.pos, ← X.core_eq]

theorem middle_cost (l o t : ℕ) :
    (X.middle l o t).Sublist (X.core l o t) ∧
    (X.core l o t).length - (X.middle l o t).length < 2 * a.q := by
  have hf : X.offset l o + (X.core l o t).length ≤
      ((X.bank l).run (roster n a.q c l)).length := by
    rw [X.physical]
    exact cursor_fit _ (o := o) (t := t)
  obtain ⟨hs, _, hd⟩ := trim_cost (X.bank l) a.pos _ hf
  rw [← X.core_eq] at hs
  exact ⟨hs, hd⟩

theorem full_present {o t : ℕ} (h : 2 * a.q ≤ (X.core l o t).length) :
    0 < (X.complete l o t).length := by
  have hm := (X.middle_cost l o t).2
  rw [middle, Bank.length] at hm
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hm
  omega

end Input
end ToralAbC.Symbolic.Replacement
