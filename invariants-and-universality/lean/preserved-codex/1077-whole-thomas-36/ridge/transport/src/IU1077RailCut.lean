import IU1077NonabelianRange
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

open Alphabet

def near (a x : G) := ∃ z ∈ A.rail a, W.d x z ≤ 20*A.D
def spanGap (x y : G) := ∃ a, A.near a x ∧ A.near a y

theorem based (x : G) : A.near x x := ⟨x,A.origin _,by rw [W.d_zero.mpr rfl]; omega⟩

theorem trivial_gap (x : G) : A.spanGap x x := ⟨x,A.based _,A.based _⟩

theorem shift_near {a x : G} (p : A.near a x) (g : G) : A.near (g*a) (g*x) := by
  obtain ⟨y,k,l⟩ := p
  exact ⟨g*y,(A.rail_left ..).mpr k,by rwa [W.d_left]⟩

theorem shift_gap {x y : G} (p : A.spanGap x y) (g : G) : A.spanGap (g*x) (g*y) := by
  obtain ⟨a,h,k⟩ := p
  exact ⟨_,A.shift_near h g,A.shift_near k g⟩

theorem move_near {a x r : G} (p : A.near a x) (k : r ∈ wheel t 1 a) :
    A.near a (r*x) := by
  obtain ⟨_,⟨i,rfl⟩,l⟩ := p
  obtain ⟨j,rfl⟩ := mem_zpowers_iff.mp k
  refine ⟨_,⟨i+j*m,rfl⟩,?_⟩
  dsimp only
  rw [pow_one,← map_zpow,MulAut.conj_apply,A.seq.periodic,← mul_assoc a,
    show a*t^j*A.f i = a*t^j*a⁻¹*(a*A.f i) by group,W.d_left]
  exact l

variable (hh : W.FourPoint δ)
include hh
theorem cut_rail {x y a : G} (big : 60*A.D < A.lens a x y) :
    ∃ u, A.near a u ∧ W.d x u + W.d u y = W.d x y ∧
      W.d x u < W.d x y ∧ W.d u y < W.d x y := by
  have := A.margin
  have l := A.long_gap hh (show 12*A.D < A.lens a x y by omega)
  let v := A.post a x
  have t := W.d_triangle v (A.post a y) y
  rw [W.d_symm (A.post a y) y] at t
  change W.d v y ≤ A.lens a x y + W.d y (A.post a y) at t
  change W.d x v + _ + _ ≤ _ at l
  obtain ⟨u,h₁,h₂⟩ := W.geodesic x y (W.d x v+1) (W.d x y - (W.d x v+1)) (by omega)
  have j := hh u v x y
  rw [W.d_symm u x,W.d_symm v x] at j
  exact ⟨u,⟨v,A.post_mem a x,by omega⟩,by omega,by omega,by omega⟩

end
end IU1077.Spin.Marking
