import IU1077MarkGate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

theorem project_gate (x : G) (j : ℤ) :
    W.d x (A.project x) + W.d (A.project x) (A.f j) ≤ W.d x (A.f j) + 5*A.D := by
  let i := A.index x
  have u : A.P.IsCut A.M A.f x i := A.index_cut x
  change W.d x (A.f i) + W.d (A.f i) (A.f j) ≤ _
  have := A.units
  by_cases l : i+1 < j
  · have q := A.forward (A.P.before_cut A.seq.line u (show i < i+1 by omega))
      (A.P.mark_ahead A.seq.line l).1
    have v := W.d_triangle x (A.f (i+1)) (A.f i)
    rw [W.d_symm (A.f (i+1)) (A.f i)] at v
    have s := W.d_triangle (A.f i) (A.f (i+1)) (A.f j)
    have := W.d_triangle (A.f (i+1)) (A.f (i+1+1)) (A.f j)
    have : W.d (A.f i) (A.f (i+1)) ≤ 2*A.D := A.seq.length i
    omega
  by_cases r : j+1 < i
  · have q := A.forward (A.P.mark_back A.seq.line (show j ≤ i-2 by omega))
      (A.P.after_cut A.seq.line u (by omega : i-2+1 < i))
    rw [show i-2+1 = i-1 by omega,W.d_symm (A.f j) x,W.d_symm (A.f (i-1)) x] at q
    have t := W.d_triangle (A.f j) (A.f (i-2)) (A.f (i-1))
    have v := W.d_triangle (A.f j) (A.f (i-1)) (A.f i)
    have g := W.d_triangle x (A.f (i-1)) (A.f i)
    have e : W.d (A.f (i-1)) (A.f (i-1+1)) ≤ 2*A.D := A.seq.length (i-1)
    rw [sub_add_cancel] at e
    rw [W.d_symm (A.f i) (A.f j)]
    omega
  have z : W.d (A.f i) (A.f j) ≤ 2*A.D := by
    rcases (show j = i+1 ∨ i = j+1 ∨ i = j by omega) with e|e|e
    · rw [e]; exact A.seq.length _
    · rw [e,W.d_symm]; exact A.seq.length _
    rw [e,W.d_zero.mpr rfl]; omega
  have q := W.d_triangle x (A.f j) (A.f i)
  rw [W.d_symm (A.f j) (A.f i)] at q
  omega

end
end IU1077.Spin.Marking
