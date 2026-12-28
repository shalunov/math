import IU1077MarkRead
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
def AxisRigid := ∀ ⦃a b x⦄, P.R a ≠ P.R b →
    P.R (x*a) = P.R a → P.R (x*b) = P.R b → x = 1

omit u in
def Flat := ∀ ⦃a b y⦄, P.R a = P.R b → P.R a ≠ P.R y → P.d y a b ≤ P.e

theorem same_step (flat : P.Flat) {a b : G} {j l : ℤ}
    (left : P.R a = P.R (f j)) (right : P.R b = P.R (f l))
    (c : P.Coherent)
    (short : ∀ y, P.R a ≠ P.R y → P.R b ≠ P.R y → P.d y a b ≤ M) :
    l ≤ j+1 := by
  by_contra! far
  let y := f (j+1)
  have na : P.R a ≠ P.R y := by rw [left]; exact u.move j
  have nb : P.R b ≠ P.R y := by
    rw [right]; exact fun e => far.ne (P.marks_differ u c e).symm
  have h := short y na nb
  have q := flat left na
  have r := flat right nb
  have t := P.tri y (f j) a (f l)
  rw [P.sym _ (f j) a] at t
  have v := P.tri y a b (f l)
  have k := (P.segment_read u (show j ≤ j+1 by omega) far).1
  have z := u.large (j+1)
  have w := u.size
  unfold y at *
  omega

theorem both_steps (flat : P.Flat) (c : P.Coherent)
    {g : ℤ → G} (v : P.Marked M g) {j k l : ℤ}
    (left : P.R (g k) = P.R (f j)) (right : P.R (g (k+1)) = P.R (f l)) :
    l = j+1 ∨ j = l+1 := by
  have ne : j ≠ l := by rintro rfl; exact v.move k (left.trans right.symm)
  rcases le_total j l with e|e
  · have := P.same_step u flat left right c (fun y a _ => v.small k y a)
    omega
  have := P.same_step u flat right left c
    (fun y _ a => by rw [P.sym]; exact v.small k y a)
  omega

end
end IU1077.Spin
