import IU1077MarkedCoset
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

abbrev D := scale A.M m

theorem units : 200*A.M ≤ A.D := scale_bound _ _
theorem margin : δ+1 ≤ A.D := by have := A.units; have := A.pos; omega

def index (x : G) := (A.P.find_cut A.seq.line A.coherent A.shadows x).choose

theorem index_cut (x : G) : A.P.IsCut A.M A.f x (A.index x) :=
  (A.P.find_cut A.seq.line A.coherent A.shadows x).choose_spec

theorem index_eq {x : G} {i : ℤ} (c : A.P.IsCut A.M A.f x i) : A.index x = i := by
  have h (k : ℤ) : k < A.index x ↔ k < i := (A.index_cut x k).trans (c k).symm
  have := h i
  have := h (A.index x)
  omega

theorem index_mark (i : ℤ) : A.index (A.f i) = i := A.index_eq (A.P.cut_at A.seq.line i)

theorem index_period (n : ℤ) (x : G) :
    A.index (t^n*x) = A.index x + n*m := by
  apply A.index_eq
  intro k
  have e := A.index_cut x (k-n*m)
  have z : A.f k = t^n * A.f (k-n*m) := by
    rw [← A.seq.periodic,sub_add_cancel]
  rw [z,A.P.left,← e]
  omega

def project (x : G) := A.f (A.index x)

theorem at_mark (i : ℤ) : A.project (A.f i) = A.f i := by rw [project,index_mark]

theorem project_period (n : ℤ) (x : G) : A.project (t^n*x) = t^n*A.project x := by
  rw [project,index_period,A.seq.periodic]; rfl

theorem forward {i : ℤ} {x y : G}
    (a : A.P.d (A.f i) (A.f i) x ≤ 2*A.M)
    (b : A.P.d (A.f i) (A.f (i+1)) y ≤ A.M) :
    W.d x (A.f i) + W.d (A.f i) (A.f (i+1)) + W.d (A.f (i+1)) y ≤ W.d x y + 20*A.M :=
  A.pass _ _ _ _ (A.seq.line.large i) (A.seq.excess i) a b

end
end IU1077.Spin.Marking
