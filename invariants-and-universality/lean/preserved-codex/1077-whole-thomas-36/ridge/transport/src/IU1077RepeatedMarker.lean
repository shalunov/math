import IU1077ProtectedMarker
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

/-- Repeat a single physical step of the mixed period. -/
def line (i : ℤ) := A.f 1 ^ i

theorem repeat_step (i : ℤ) : A.line (i+1) = A.line i * A.f 1 := zpow_add_one .. 

theorem repeat_jump (i : ℤ) : A.P.jump A.line i = A.P.jump A.f 0 := by
  rw [jump,jump,repeat_step,A.seq.zero,zero_add,← A.P.left (A.line i) 1,
    mul_one]

theorem repeated : A.P.Marked A.M A.line where
  size := A.seq.line.size
  large i := by rw [A.repeat_jump]; exact A.seq.line.large _
  move i := by
    have n := A.seq.line.move 0
    rw [A.seq.zero,zero_add] at n
    intro e
    rw [repeat_step] at e
    exact n ((A.P.spin_left 1 (A.f 1) (A.line i)).mp (by rwa [mul_one]))
  small i b n := by
    rw [repeat_step,← A.P.left (A.line i)⁻¹ b,inv_mul_cancel,inv_mul_cancel_left]
    have p : A.P.R (A.f 0) ≠ A.P.R ((A.line i)⁻¹*b) := by
      rw [A.seq.zero]
      intro e
      have g := (A.P.spin_left _ _ (A.line i)).mpr e
      rw [mul_one,mul_inv_cancel_left] at g
      exact n g
    simpa only [A.seq.zero,zero_add] using A.seq.line.small 0 _ p

theorem signal {a : G} {i j k p q : ℤ}
    (x : A.P.IsCut A.M A.f (a*A.line p) i)
    (y : A.P.IsCut A.M A.f (a*A.line q) j) (l : i < k) (r : k+1 < j) :
    ∃ n : ℤ, 0 = k + n*m := by
  obtain ⟨big,v⟩ := A.P.sees A.seq.line x y l r
  let g := fun b => a*A.line b
  have h := A.P.moved_marks A.repeated a
  have b : ∃ z, Similar A.M (A.P.jump g z)
      (A.P.d (A.f k) (a*A.line p) (a*A.line q)) := by
    rcases le_total p q with e|e
    · obtain ⟨s,_,_,_,u⟩ := A.P.recognize h A.coherent e
        (a := A.f k) (show 4*A.M < A.P.d (A.f k) (a*A.line p) (a*A.line q) by omega)
      exact ⟨s,u⟩
    rw [A.P.sym _ (a*A.line p) (a*A.line q)] at big ⊢
    obtain ⟨s,_,_,_,u⟩ := A.P.recognize h A.coherent e (a := A.f k)
      (show 4*A.M < A.P.d (A.f k) (a*A.line q) (a*A.line p) by omega)
    exact ⟨s,u⟩
  obtain ⟨z,c⟩ := b
  unfold g at c
  rw [A.P.mark_shift,A.repeat_jump] at c
  obtain ⟨n,u,_⟩ := (A.seq.code k 0 (by unfold Similar at *; unfold closeJump; omega)).1
  refine ⟨n,?_⟩
  rw [← A.seq.periodic] at u
  exact A.P.marks_differ A.seq.line A.coherent (congrArg A.P.R u)

end
end IU1077.Spin.Marking
