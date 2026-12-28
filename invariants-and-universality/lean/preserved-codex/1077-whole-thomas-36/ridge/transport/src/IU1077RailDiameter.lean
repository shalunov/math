import IU1077RailCut
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet

theorem gap_turn (hh : W.FourPoint δ) {a x y : G} (b : A.spanGap x y)
    (big : 7*(20*A.D) < A.lens a x y) {s : G} (hs : s ∈ wheel t 1 a) :
    A.spanGap x (s*y) := by
  obtain ⟨z,⟨p,hp,lp⟩,q,hq,lq⟩ := b
  have same : z ∈ track t a := by
    by_contra ne
    have u := A.separated ne hp hq
    have v := A.lens_bound hh a x p
    have t := A.lens_bound hh a q y
    rw [W.d_symm q y] at t
    have r : A.lens a x y ≤ A.lens a x p + A.lens a p y := W.d_triangle ..
    have r' : A.lens a p y ≤ A.lens a p q + A.lens a q y := W.d_triangle ..
    omega
  exact ⟨z,⟨p,hp,lp⟩,A.move_near ⟨q,hq,lq⟩ ((wheel_same t 1 same) ▸ hs)⟩

variable {E : Type} [Group E] {f : G →* E} {V : Alphabet E}
  (pr : W.Projects V f) (ft : f t = 1) (hm : 0 < m)
include pr ft hm

theorem period_radius {a p : G} (hp : p ∈ A.rail a) :
    V.d (f a) (f p) ≤ 2*A.D*m := by
  obtain ⟨i,rfl⟩ := hp
  let k := phase m i
  have h : k < m := phase_lt hm i
  obtain ⟨n,r⟩ := phase_step hm (show phase m (k:ℤ) = phase m i from phase_at h)
  have eq : f (a*A.f i) = f (a*A.f k) := by
    conv => lhs; rw [r,A.seq.periodic,map_mul,map_mul,map_zpow,ft,one_zpow,one_mul,← map_mul]
  dsimp only
  rw [eq]
  have z := A.across 0 k
  rw [A.seq.zero,zero_add] at z
  apply (project_le pr _ _).trans
  rw [W.length_translate]
  exact z.trans (Nat.mul_le_mul_left _ h.le)

theorem rail_image (a x y : G) (hx : x ∈ A.rail a) (hy : y ∈ A.rail a) :
    V.d (f x) (f y) ≤ 4*A.D*m := by
  have u := A.period_radius pr ft hm hx
  rw [V.d_symm] at u
  have k := A.period_radius pr ft hm hy
  have := V.d_triangle (f x) (f a) (f y)
  rw [mul_assoc] at u k ⊢
  omega

end
end IU1077.Spin.Marking
