import IU1077Delta
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G E : Type} [Group G] [Group E] {K : ℕ}

open scoped Pointwise
variable (S : Spin E K) (π : E →* G) (W : Alphabet G)

def tube (H : Subgroup E) (n : ℕ) := (H : Set E) * (π ⁻¹' W.ball n)

theorem tube_stable (H : Subgroup E) (n) : Stable H (tube π W H n) := by
  rintro g hg _ ⟨u,hu,v,hv,rfl⟩
  exact ⟨g*u,H.mul_mem hg hu,v,hv,mul_assoc ..⟩

theorem tube_base (H : Subgroup E) {n} {u} (h : π u ∈ W.ball n) : u ∈ tube π W H n :=
  ⟨1,H.one_mem,u,h,one_mul _⟩

theorem tube_one (H : Subgroup E) (n) : (1 : E) ∈ tube π W H n :=
  tube_base π W H (W.mono (Nat.zero_le n) (by rw [map_one,Alphabet.ball,pow_zero,Set.mem_one]))

def upstairs : ℕ → Subgroup E
  | 0 => ⊥
  | n+1 => S.extend (upstairs n) (tube π W (upstairs n) (n+1))

theorem upstairs_mono : Monotone (S.upstairs π W) :=
  monotone_nat_of_le_succ (fun _ => S.part _ _)

variable (onto : Surjective π)
  (small : ∀ a x y, π y ∈ W.letters → S.d a x (x*y) ≤ S.e)
include onto small
theorem tube_grow {H : Subgroup E} {n : ℕ}
    (l : S.Shallow H (tube π W H n) 16) :
    S.Shallow H (tube π W H (n+1)) 18 := by
  have split {u} (h : u ∈ tube π W H (n+1)) :
      ∃ v ∈ tube π W H n, ∃ y, π y ∈ W.letters ∧ u = v*y := by
    obtain ⟨g,hg,z,hz,rfl⟩ := h
    change π z ∈ W.ball (n+1) at hz
    rw [Alphabet.ball,pow_succ] at hz
    obtain ⟨a,ha,b,hb,e⟩ := Set.mem_mul.mp hz
    obtain ⟨v,rfl⟩ := onto a
    exact ⟨g*v,⟨g,hg,v,ha,rfl⟩,v⁻¹*z,by rw [map_mul,map_inv,← e,inv_mul_cancel_left];exact hb,
      by rw [mul_assoc,mul_inv_cancel_left]⟩
  intro a ha x hx y hy
  obtain ⟨v,hv,r,hr,rfl⟩ := split hx
  obtain ⟨w,hw,s,hs,rfl⟩ := split hy
  have := l ha hv hw
  have := small a v r hr
  have := small a w s hs
  have p := S.tri a (v*r) v w
  rw [S.sym a (v*r) v] at p
  have := S.tri a (v*r) w (w*s)
  omega

end
end IU1077.Spin
