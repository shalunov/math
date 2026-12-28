import RiseQuotient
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

def Follows (V : ZFCModel.{0}) (G : Set V.obj) (x z : V.obj) := ∃ p ∈ G, V.atPair x z p

theorem same_children (M : Presentation O) (g : Generic O G) (w : Visible e F' G)
    (ih : ∀ z t, Follows V G x z → Follows V G y t →
      (interpret W' F' (e.j z) = interpret W' F' (e.j t) ↔ g.name z = g.name t)) :
    interpret W' F' (e.j x) = interpret W' F' (e.j y) ↔ g.name x = g.name y := by
  constructor
  · intro u
    apply extensional M g
    intro a
    constructor
    · intro h
      obtain ⟨z,p,k,l,rfl⟩ := (g.members _ _).mp h
      have m := (visible_members w x _).mpr ⟨z,⟨p,k,l⟩,rfl⟩
      rw [u] at m
      obtain ⟨t,⟨q,i,j⟩,b⟩ := (visible_members w _ _).mp m
      exact (g.members _ _).mpr ⟨t,q,i,j,((ih z t ⟨p,k,l⟩ ⟨q,i,j⟩).mp b.symm).symm⟩
    intro h
    obtain ⟨t,q,i,j,rfl⟩ := (g.members _ _).mp h
    have m := (visible_members w y _).mpr ⟨t,⟨q,i,j⟩,rfl⟩
    rw [←u] at m
    obtain ⟨z,⟨p,k,l⟩,b⟩ := (visible_members w _ _).mp m
    exact (g.members _ _).mpr ⟨z,p,k,l,(ih z t ⟨p,k,l⟩ ⟨q,i,j⟩).mp b⟩
  intro u
  apply W'.laws.ext
  intro a
  rw [visible_members w,visible_members w]
  constructor
  · rintro ⟨z,⟨p,k,l⟩,rfl⟩
    have m := (g.members _ x).mpr ⟨z,p,k,l,rfl⟩
    rw [u] at m
    obtain ⟨t,q,i,j,b⟩ := (g.members _ _).mp m
    exact ⟨t,⟨q,i,j⟩,((ih z t ⟨p,k,l⟩ ⟨q,i,j⟩).mpr b.symm).symm⟩
  rintro ⟨t,⟨q,i,j⟩,rfl⟩
  have m := (g.members _ y).mpr ⟨t,q,i,j,rfl⟩
  rw [←u] at m
  obtain ⟨z,p,k,l,b⟩ := (g.members _ _).mp m
  exact ⟨z,⟨p,k,l⟩,(ih z t ⟨p,k,l⟩ ⟨q,i,j⟩).mpr b⟩

end IU13B2.Dyadic.InternalTree.Rise
