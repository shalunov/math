import IU1077SpinReduce
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

variable {H : Subgroup G} {Y : Set G} {a b x y g r : G} {i : Option G}

theorem head_visible (t : P.Reduced H Y (some a) g) : P.Visible H Y a := by
  cases t with | step v _ _ _ _ => exact v

theorem neighbor (v : P.Visible H Y a) (h : P.R a ≠ P.R b)
    (e : P.d b x a ≤ 2*P.e) : P.Near Y b x := by
  obtain ⟨u,hu,small⟩ := P.nearby v h
  exact ⟨u,hu,(P.tri b x a u).trans (by omega)⟩

theorem push_far (l : P.Shallow H Y 18) (v : P.Visible H Y a)
    (hr : r ∈ P.R a) (n : r ≠ 1) (u : P.Near Y a x) (w : P.Near Y a y) :
    K + 70*P.e < P.d a x (r*y) := by
  have := P.near_le l v.1 w u
  have := P.large hr n y
  have := P.tri a y x (r*y)
  omega

variable (s : Stable H Y) (l : P.Shallow H Y 18)
include s l

theorem pivot (t : P.Reduced H Y i g) (hy : y ∈ Y) :
    ∀ a, i = some a → ∀ x, P.Near Y a x → K + 70*P.e < P.d a x (g*y) := by
  induction t with
  | old h => intro a h'; contradiction
  | @step a r i g v hr n diff tail ih =>
    intro c eq x hx
    obtain rfl := Option.some.inj eq
    rw [mul_assoc]
    apply P.push_far l v hr n hx
    cases i with
    | none =>
      cases tail with | old h => exact P.inside _ (s h hy)
    | some b =>
      have vb := P.head_visible tail
      have ne := diff b rfl
      have k := ih b rfl a (P.near_visible v ne.symm)
      rw [P.sym b] at k
      have w := P.apart ne (g*y) (by omega)
      exact P.neighbor vb ne (by omega)

theorem preserve_wide (h1 : (1 : G) ∈ Y) (wide : P.Wide H) :
    P.Wide (P.extend H Y) := by
  intro g hg hn
  obtain ⟨i,t⟩ := P.reduced_word s hg
  cases i with
  | none => cases t with | old h => exact wide _ h hn
  | some a =>
    have := P.pivot s l t h1 a rfl 1 (P.inside _ h1)
    rw [mul_one] at this
    exact ⟨a,by omega⟩

end
end IU1077.Spin
