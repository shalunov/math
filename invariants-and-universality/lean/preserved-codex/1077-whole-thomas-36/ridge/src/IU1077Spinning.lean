import IU1077ManyMarks
import IU1077NoAxisFlip
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077
noncomputable section
open Function Subgroup Set

/-- Projection distances and their spinning subgroups. The indices
are group elements, with possibly many names for each axis. -/
structure Spin (G : Type) [Group G] (K : ℕ) where
  d : G → G → G → ℕ
  R : G → Subgroup G
  e : ℕ
  zero : ∀ a x, d a x x = 0
  sym : ∀ a x y, d a x y = d a y x
  tri : ∀ a x y z, d a x z ≤ d a x y + d a y z
  left : ∀ g a x y, d (g*a) (g*x) (g*y) = d a x y
  move : ∀ g a, R (g*a) = (R a).map (MulAut.conj g).toMonoidHom
  turn : ∀ {a r}, r ∈ R a → ∀ x y, d a (r*x) (r*y) = d a x y
  large : ∀ {a r}, r ∈ R a → r ≠ 1 → ∀ x, K + 100*e < d a x (r*x)
  apart : ∀ {a b}, R a ≠ R b → ∀ x, e < d a x b → d b x a ≤ e
  thin : ∀ {a b r}, R a ≠ R b → r ∈ R a → d b a (r*a) ≤ e

namespace Spin
variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

def Visible (H : Subgroup G) (Y : Set G) (a : G) :=
  ¬ P.R a ≤ H ∧ ∃ u ∈ Y, ∃ v ∈ Y, 10*P.e < P.d a u v

def frontier (H : Subgroup G) (Y : Set G) : Set G :=
  {r | r ∈ H ∨ ∃ a, P.Visible H Y a ∧ r ∈ P.R a}

def extend (H : Subgroup G) (Y : Set G) := closure (P.frontier H Y)
def Near (Y : Set G) (a x : G) := ∃ y ∈ Y, P.d a x y ≤ 3*P.e

def Shallow (H : Subgroup G) (Y : Set G) (n : ℕ) :=
  ∀ ⦃a⦄, ¬ P.R a ≤ H → ∀ ⦃x⦄, x ∈ Y → ∀ ⦃y⦄, y ∈ Y → P.d a x y ≤ n*P.e

def Wide (H : Subgroup G) := ∀ g ∈ H, g ≠ 1 → ∃ a, K < P.d a 1 g

def Stable (H : Subgroup G) (Y : Set G) := ∀ ⦃g⦄, g ∈ H → ∀ ⦃x⦄, x ∈ Y → g*x ∈ Y

variable {H : Subgroup G} {Y : Set G} {a b x y : G}
theorem part (H Y) : H ≤ P.extend H Y :=
  fun _ hg => subset_closure (Or.inl hg)

theorem included (v : P.Visible H Y a) : P.R a ≤ P.extend H Y :=
  fun _ hr => subset_closure (Or.inr ⟨a,v,hr⟩)

theorem outside (H Y) : P.Shallow (P.extend H Y) Y 10 := by
  intro a ha u hu v hv
  by_contra! t
  exact ha (P.included ⟨fun s => ha (s.trans (P.part _ _)),u,hu,v,hv,t⟩)

theorem nearby (v : P.Visible H Y a) (ne : P.R a ≠ P.R b) :
    ∃ u ∈ Y, P.d b a u ≤ P.e := by
  obtain ⟨u,hu,w,hw,h⟩ := v.2
  have := P.tri a u b w
  rw [P.sym a b w] at this
  rcases (show P.e < P.d a u b ∨ P.e < P.d a w b by omega) with l|l
  · exact ⟨u,hu,(P.sym b a u).le.trans (P.apart ne _ l)⟩
  exact ⟨w,hw,(P.sym b a w).le.trans (P.apart ne _ l)⟩

theorem near_visible (v : P.Visible H Y a) (ne : P.R a ≠ P.R b) : P.Near Y b a := by
  obtain ⟨u,hu,t⟩ := P.nearby v ne
  exact ⟨u,hu,by omega⟩

theorem inside (a) (hx : x ∈ Y) : P.Near Y a x := ⟨x,hx,by rw [P.zero]; omega⟩

theorem near_le {n : ℕ} (l : P.Shallow H Y n) (h : ¬ P.R a ≤ H)
    (u : P.Near Y a x) (v : P.Near Y a y) : P.d a x y ≤ n*P.e+6*P.e := by
  obtain ⟨p,hp,bp⟩ := u
  obtain ⟨q,hq,bq⟩ := v
  have := l h hp hq
  have := P.tri a x p q
  have t := P.tri a x q y
  rw [P.sym a q y] at t
  omega
end Spin

end
end IU1077
