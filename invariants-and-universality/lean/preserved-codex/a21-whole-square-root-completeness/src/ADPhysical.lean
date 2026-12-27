import ADInteriors

/-! Read a physical column of the actual decorated twist at its true
position including the reduced-residue start of its repeated body. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

variable {x : Tape Letter} {a : ℤ} {n l c : ℕ} {θ : Angle}

def frontSize (n : ℕ) (θ : Angle) (m d : ℕ) := θ.q - residue n θ m d

theorem front_bounds (n : ℕ) (θ : Angle) (m d : ℕ) :
    1 ≤ frontSize n θ m d ∧ frontSize n θ m d ≤ θ.q := by
  have : residue n θ m d < θ.q := Nat.mod_lt _ θ.pos
  unfold frontSize
  omega

theorem physical_occurs {w : Fin (Twist.blocks n θ.q*c) → List Letter}
    (hl : 2 ≤ l) (hw : ∀ i, (w i).length = θ.q)
    (h : occurs x a (twist n θ c l w))
    (m : Fin θ.q) (d : Fin (Twist.blocks n θ.q)) (i : Fin c) :
    occurs x (a + ((m.val:ℤ)*(Twist.blocks n θ.q*c) +
      (finProdFinEquiv (d,i)).val) * l * θ.q + frontSize n θ m.val d.val)
      (repeatWord (l-1) (w (finProdFinEquiv (d,i)))) := by
  let F (u : Fin θ.q) (v : Fin (Twist.blocks n θ.q)) (r : Fin c) :=
    block n θ l u.val v.val (w (finProdFinEquiv (v,r)))
  have bl (u v r) : (F u v r).length = l*θ.q :=
    block_length n θ hl _ _ (hw _)
  have cl (u v) : (cat (F u v)).length = c*(l*θ.q) := cat_length (bl u v)
  have dl (u) : (cat fun v => cat (F u v)).length = Twist.blocks n θ.q*(c*(l*θ.q)) :=
    cat_length (cl u)
  have hh := cat_occurs (bl m d) (cat_occurs (cl m) (cat_occurs dl h m) d) i
  unfold F block at hh
  have he := left_occurs (right_occurs hh)
  rw [List.length_replicate] at he
  convert he using 1
  rw [finProdFinEquiv_apply_val,frontSize]
  push_cast
  ring

end ToralAbC.Nested.Descent.Shift
