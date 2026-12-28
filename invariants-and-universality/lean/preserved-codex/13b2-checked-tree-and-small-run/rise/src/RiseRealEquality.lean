import RiseSegments
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

theorem digit_equality {V K E : ZFCModel.{0}} (u : Inclusion V K) (v : Inclusion V E)
    (j : Inclusion K E) (k : ∀ x, j.j (u.j x) = v.j x)
    {y : K.obj} {z : E.obj} (a : K.mem y (C K)) (b : E.mem z (C E))
    (h : ∀ i, V.mem i V.omega → (K.mem (u.j i) y ↔ E.mem (v.j i) z)) :
    j.j y = z := by
  apply E.laws.ext
  intro x
  by_cases d : E.mem x E.omega
  · obtain ⟨i,m,rfl⟩ := (digit v _).mp d
    apply Iff.trans _ (h _ m)
    rw [←k]
    exact j.mem _ _
  refine iff_of_false (fun i => d ?_) (fun i => d (((E.laws.power_spec _ _).mp b) _ i))
  obtain ⟨x,m,rfl⟩ := (j.members _ _).mp i
  exact j.natural ▸ (j.mem _ _).mpr (((K.laws.power_spec _ _).mp a) _ m)

theorem graph_ext (l : V.Map f X Y) (m : V.Map g X Z) (z : ∀ i, V.mem i X → V.app f i = V.app g i) :
    f = g := by
  apply V.laws.ext
  intro t
  constructor
  · intro u
    obtain ⟨i,s,rfl⟩ := l.1 _ u
    rw [z _ s]
    exact (m.2 _ s).2
  intro u
  obtain ⟨i,s,rfl⟩ := m.1 _ u
  rw [←z _ s]
  exact (l.2 _ s).2

theorem arrays_equal {V K E : ZFCModel.{0}} (u : Inclusion V K) (v : Inclusion V E)
    (j : Inclusion K E) (k : ∀ x, j.j (u.j x) = v.j x)
    (a : u.j V.omegaOne = K.omegaOne) (b : v.j V.omegaOne = E.omegaOne)
    {y : K.obj} {z : E.obj} (l : K.Map y K.omegaOne (C K)) (m : E.Map z E.omegaOne (C E))
    (h : ∀ i, V.mem i V.omegaOne → ∀ n, V.mem n V.omega →
      (K.mem (u.j n) (K.app y (u.j i)) ↔ E.mem (v.j n) (E.app z (v.j i)))) :
    j.j y = z := by
  rw [←a] at l
  rw [←b] at m
  have w := lift_map j l
  rw [k] at w
  apply graph_ext w m
  intro x i
  obtain ⟨i,t,rfl⟩ := (v.members _ _).mp i
  have p := l.2 _ ((u.mem _ _).mpr t)
  have e := (j.graph _ _ _).mpr p.2
  rw [k] at e
  rw [map_at w e]
  exact digit_equality u v j k p.1 (m.2 _ ((v.mem _ _).mpr t)).1 (h _ t)

end IU13B2.Dyadic.InternalTree.Rise
