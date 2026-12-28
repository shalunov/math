import IU1077AxisPoints
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G)
variable {A : Set G} {x y p q : G} {δ : ℕ} (hh : W.FourPoint δ)

def Closest (A : Set G) (x p : G) := p ∈ A ∧ ∀ z ∈ A, W.d x p ≤ W.d x z
def Captures (A : Set G) (K : ℕ) :=
  ∀ ⦃x p : G⦄, W.Closest A x p → ∀ ⦃q : G⦄, q ∈ A → W.d x p + W.d p q ≤ W.d x q + K

theorem has_closest (x : G) (h : A.Nonempty) : ∃ p : G, W.Closest A x p := by
  obtain ⟨z,hz⟩ := h
  have ex : ∃ i, ∃ p ∈ A, W.d x p = i := ⟨_,z,hz,rfl⟩
  obtain ⟨p,hp,e⟩ := Nat.find_spec ex
  exact ⟨p,hp,fun y hy => e.le.trans (Nat.find_min' ex ⟨y,hy,rfl⟩)⟩

theorem gate_mul (g : G) (hp : W.Closest A x p) :
    W.Closest ((g*·) '' A) (g*x) (g*p) := by
  refine ⟨mem_image_of_mem _ hp.1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [W.d_left,W.d_left]
  exact hp.2 _ hz

include hh

theorem power_gate {w : G} {C : ℕ} (line : W.LinearAxis w C) :
    W.Captures (zpowers w) (C+4*δ+1+W.d 1 w) := by
  intro x p hp q hq
  by_cases near : W.d p q < C+2*δ+1
  · have := hp.2 q hq
    omega
  obtain ⟨r,hr,lo,hi,add⟩ := W.axis_sample line hp.1 hq (not_lt.mp near)
  have n := hp.2 _ hr
  have a := hh x r p q
  rw [W.d_symm r p] at a
  omega

theorem projection_gap {K : ℕ} (a : W.Captures A K)
    (hp : W.Closest A x p) (hq : W.Closest A y q)
    (big : K+δ < W.d p q) :
    W.d x p + W.d p q + W.d y q ≤ W.d x y + 2*K + 2*δ := by
  have t := hh x q y p
  rw [W.d_symm q p,W.d_symm q y] at t
  have u := a hp hq.1
  have v := a hq hp.1
  rw [W.d_symm q p] at v
  omega

theorem displacement {z b : G} {R J : ℕ} (hx : W.d x (b*x) ≤ R)
    (hy : W.d y (b*y) ≤ R) (hz : W.d x z + W.d z y ≤ W.d x y + J) :
    W.d z (b*z) ≤ R+J+2*δ := by
  have p := W.d_triangle x (b*x) (b*z)
  have q := W.d_triangle y (b*y) (b*z)
  rw [W.d_left,W.d_symm x (b*z)] at p
  rw [W.d_left,W.d_symm y (b*z),W.d_symm y z] at q
  have t := hh z (b*z) x y
  rw [W.d_symm z x] at t
  omega

end
end IU1077.Alphabet
