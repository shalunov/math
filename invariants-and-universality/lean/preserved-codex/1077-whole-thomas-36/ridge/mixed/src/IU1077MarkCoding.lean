import IU1077MarkAdjacency
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K M : ℕ} (P : Spin G K)
variable {f : ℤ → G} (u : P.Marked M f)
include u

omit u in
def closeJump (f : ℤ → G) (M : ℕ) (i j : ℤ) :=
  P.jump f i ≤ P.jump f j + 6*M ∧ P.jump f j ≤ P.jump f i + 6*M

omit u in
def Coded (M : ℕ) (f : ℤ → G) (t : G) :=
  ∀ i j, P.closeJump f M i j →
    (∃ n : ℤ, f j = t^n*f i ∧ f (j+1) = t^n*f (i+1)) ∧
    ¬ P.closeJump f M (i+1) (j-1)

variable {t : G} (co : P.Coherent) (flat : P.Flat) (rigid : P.AxisRigid)
    (code : P.Coded M f t)

include co
theorem copied {i j k p q : ℤ} {a : G}
    (x : P.IsCut M f (a*f p) i) (y : P.IsCut M f (a*f q) j)
    (l : i < k) (r : k+1 < j) :
    ∃ z, P.R (f k) = P.R (a*f z) ∧ P.closeJump f M k z := by
  obtain ⟨big,v⟩ := P.sees u x y l r
  let g := fun j => a*f j
  have h := P.moved_marks u a
  have u' : ∃ z, P.R (g z) = P.R (f k) ∧ Similar M (P.jump g z)
      (P.d (f k) (a*f p) (a*f q)) := by
    rcases le_total p q with e|e
    · obtain ⟨s,_,_,b,t⟩ := P.recognize h co e
        (a := f k) (show 4*M < P.d (f k) (a*f p) (a*f q) by omega)
      exact ⟨s,b,t⟩
    rw [P.sym _ (a*f p) (a*f q)] at big ⊢
    obtain ⟨s,_,_,b,t⟩ := P.recognize h co e (a := f k)
      (show 4*M < P.d (f k) (a*f q) (a*f p) by omega)
    exact ⟨s,b,t⟩
  obtain ⟨z,e,b⟩ := u'
  unfold g at b
  rw [P.mark_shift] at b
  exact ⟨z,e.symm,by unfold closeJump; unfold Similar at *; omega⟩

end
end IU1077.Spin
