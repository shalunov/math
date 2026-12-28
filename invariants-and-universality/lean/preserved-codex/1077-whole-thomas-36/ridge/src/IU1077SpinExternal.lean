import IU1077SpinPivot
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

variable {H : Subgroup G} {Y : Set G} {a b x y g r d : G} {i : Option G}
    (s : Stable H Y) (l : P.Shallow H Y 18)

theorem across (v : P.Visible H Y a) (ne : P.R a ≠ P.R d) (hr : r ∈ P.R a)
    (hx : P.d d x a ≤ P.e) : P.Near Y (r⁻¹*d) (r⁻¹*x) := by
  have t := P.thin ne hr
  have u := P.tri d x a (r*a)
  have f := P.shift_diff r⁻¹ ne
  have e : P.R (r⁻¹*a) = P.R a := by
    rw [P.move]
    ext z
    constructor
    · rintro ⟨k,hk,rfl⟩
      change r⁻¹*k*(r⁻¹)⁻¹ ∈ _
      exact mul_mem (mul_mem (inv_mem hr) hk) (inv_mem (inv_mem hr))
    intro hz
    exact ⟨r*z*r⁻¹,mul_mem (mul_mem hr hz) (inv_mem hr),by
      change r⁻¹*(r*z*r⁻¹)*(r⁻¹)⁻¹ = z
      group⟩
  rw [e] at f
  apply P.neighbor v f
  have j := P.left r⁻¹ d x (r*a)
  rw [inv_mul_cancel_left] at j
  omega

include l in
theorem retreat (v : P.Visible H Y a) (hr : r ∈ P.R a) (n : r ≠ 1)
    (hx : P.Near Y a x) (vb : P.Visible H Y b) (ne : P.R b ≠ P.R a) :
    P.Near Y b (r⁻¹*x) := by
  have h := P.push_far l v (inv_mem hr) (inv_ne_one.mpr n) (P.near_visible vb ne) hx
  rw [P.sym a] at h
  have := P.apart ne.symm (r⁻¹*x) (by omega)
  exact P.neighbor v ne.symm (by omega)

include s l

/-- Bounded projection survives an arbitrary number of spins. The
induction moves the original test point, avoiding an additive loss
for every letter of a reduced product. -/
theorem external (t : P.Reduced H Y i g) (hy : y ∈ Y)
    (hd : ¬ P.R d ≤ P.extend H Y) (hx : P.Near Y d x)
    (start : ∀ a, i = some a → P.Near Y a x) :
    P.d d x (g*y) ≤ 16*P.e := by
  induction t generalizing d x with
  | old h =>
    have z := P.near_le (P.outside H Y) hd hx (P.inside d (s h hy))
    omega
  | @step a r i u v hr n diff tail ih =>
    have ne : P.R a ≠ P.R d := fun e => hd (e ▸ P.included v)
    have hay := start a rfl
    have far := P.pivot s l (.step v hr n diff tail) hy a rfl x hay
    by_cases sm : P.d d (r*u*y) a ≤ P.e
    · have hb := P.neighbor v ne (x := r*u*y) (by omega)
      have := P.near_le (P.outside H Y) hd hx hb
      omega
    have aux : P.d a (r*u*y) d ≤ P.e := P.apart ne.symm _ (lt_of_not_ge sm)
    have z := P.tri a x d (r*u*y)
    rw [P.sym a d] at z
    have xx := P.apart ne x (by omega)
    have t' := P.across v ne hr xx
    have h' := P.shift_out (inv_mem (P.included v hr)) hd
    have p := ih h' t' (by
      intro b hb
      subst i
      exact P.retreat l v hr n hay (P.head_visible tail) (diff b rfl))
    rw [← P.left r⁻¹ d x (r*u*y),mul_assoc r u y,inv_mul_cancel_left]
    exact p

end
end IU1077.Spin
