import VOrbits

/-! The actual displaced crops, retaining inherited markers. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History


open Spacer Decoration
variable (T : Trees) (e : Tolerances) (n : ℕ)

def bodies (j : Row T (n+1)) (z : Column T e n) :=
  name T e true n (old T e n j z)

theorem body_length (j : Row T (n+1)) (z : Column T e n) :
    (bodies T e n j z).length = (angle T e n).q :=
  (name_length T e true n _).trans (decorated_length T e n)

theorem read_twist (j : Row T (n+1)) :
    name T e true (n+1) j =
    twist n (angle T e n) (frame T e n).grid.c.val (ell T e n) (bodies T e n j) := by
  rw [name]
  rfl

def core (j : Row T (n+1)) (o L : ℕ) :=
  twistCore n (angle T e n) (frame T e n).grid.c.val (ell T e n) (bodies T e n j) o L

theorem retained (j : Row T (n+1)) {o L : ℕ} (h : o+L ≤ (angle T e (n+1)).q) :
    (core T e n j o L).Sublist (crop (name T e true (n+1) j) o L) ∧
    L - (core T e n j o L).length ≤ allowance (angle T e n).q (ell T e n) L := by
  obtain ⟨hs,_,hl⟩ := twist_delete (n:=n) (a:=angle T e n) (c:=(frame T e n).grid.c.val)
    (two T e n) (body_length T e n j) o L
  rw [← read_twist] at hs hl
  rw [crop_exact (by rw [name_length,decorated_length]; exact h)] at hl
  exact ⟨hs,hl⟩

theorem crop_loss (j k : Row T (n+1)) {o L p K : ℕ}
    (h : o + L ≤ (angle T e (n+1)).q) (h' : p + K ≤ (angle T e (n+1)).q) :
    fbar (core T e n j o L) (core T e n k p K) - penalty (angle T e n).q (ell T e n) L K ≤
      fbar (crop (name T e true (n+1) j) o L) (crop (name T e true (n+1) k) p K) := by
  rw [read_twist,read_twist]
  apply twist_loss (n:=n) (a:=angle T e n) (c:=(frame T e n).grid.c.val)
    (two T e n) (body_length T e n j) (body_length T e n k)
  · rwa [← read_twist,name_length,decorated_length]
  · rwa [← read_twist,name_length,decorated_length]

end ToralAbC.Nested.Variable
