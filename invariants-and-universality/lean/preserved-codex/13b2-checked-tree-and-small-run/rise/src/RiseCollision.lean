import RiseDistinct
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

theorem read_sign (_o : OrderOn V Q L) (m : Meets V Q L G) (j : p ∈ G)
    (w : HasValue V Q L U α i p ∨ Minus V Q L U α i p) :
    Bank13B2.read V G U (V.ordered α i) ↔ HasValue V Q L U α i p := by
  constructor
  · rintro ⟨q,v,d⟩
    rcases w with a|a
    · exact a
    obtain ⟨z,t,r,k⟩ := m.directed _ _ j v
    exact (a _ (m.inside _ t) r ⟨_,rfl,m.inside _ t,_,m.inside _ v,d,k⟩).elim
  rintro ⟨_,rfl,_,_,y,b,l⟩
  exact ⟨_,m.weak _ _ j y l,b⟩

theorem same_read (o : OrderOn V Q L) (h : Generic (internalOrder o) G) (j : p ∈ G)
    (w : ForcesSame V Q L U V.omega α β p) (i₀ : V.mem i V.omega) :
    Bank13B2.read V G U (V.ordered α i) ↔ Bank13B2.read V G U (V.ordered β i) := by
  obtain ⟨D,d⟩ := V.cut Q (push Q (push L (push U (push α (push β (V.env i))))))
    (fun s => (HasValue V (s 1) (s 2) (s 3) (s 4) (s 6) (s 0) ∧
      HasValue V (s 1) (s 2) (s 3) (s 5) (s 6) (s 0)) ∨
      (Minus V (s 1) (s 2) (s 3) (s 4) (s 6) (s 0) ∧ Minus V (s 1) (s 2) (s 3) (s 5) (s 6) (s 0)))
    (by unfold Minus HasValue Bank13B2.positive; int16410)
  have m := (meeting_iff _).mp h
  obtain ⟨q,g,a|a⟩ := h.ground D
  · rcases ((d _).mp a).2 with k|k
    · exact iff_of_true ((read_sign o m g (.inl k.1)).mpr k.1) ((read_sign o m g (.inl k.2)).mpr k.2)
    have r := o.refl _ (m.inside _ g)
    exact iff_of_false (fun u => k.1 _ (m.inside _ g) r ((read_sign o m g (.inr k.1)).mp u))
      (fun u => k.2 _ (m.inside _ g) r ((read_sign o m g (.inr k.2)).mp u))
  obtain ⟨s,f,sp,sq⟩ := m.directed _ _ j g
  obtain ⟨z,y,e,t⟩ := w _ _ i₀ (m.inside _ f) sp
  exact (a z ⟨y,m.inside _ g,o.transitive _ _ _ y (m.inside _ f) (m.inside _ g) e sq⟩
    ((d _).mpr ⟨y,t⟩)).elim

def Collision (V : ZFCModel.{0}) (Q L U o Ω p : V.obj) :=
  ∃ α β, V.mem α Ω ∧ V.mem β Ω ∧ α ≠ β ∧ ForcesSame V Q L U o α β p

theorem no_collision (o : OrderOn V Q L) (h : Generic (internalOrder o) G)
    (inj : ∀ α β, V.mem α V.omegaTwo → V.mem β V.omegaTwo →
      (∀ i, V.mem i V.omega → (Bank13B2.read V G U (V.ordered α i) ↔
        Bank13B2.read V G U (V.ordered β i))) → α = β) :
    ∃ p, V.mem p Q ∧ ∀ q, V.mem q Q → V.atPair L q p → ¬Collision V Q L U V.omega V.omegaTwo q := by
  obtain ⟨D,d⟩ := V.cut Q (push Q (push L (push U (push V.omega (V.env V.omegaTwo)))))
    (fun s => Collision V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by unfold Collision ForcesSame Minus HasValue Bank13B2.positive; int16410)
  obtain ⟨p,g,m|m⟩ := h.ground D
  · obtain ⟨_,_,_,x,y,e,l⟩ := (d _).mp m
    exact (e (inj _ _ x y (fun _ i => same_read o h g l i))).elim
  exact ⟨p,h.valid _ g,fun _ b e k => m _ ⟨b,h.valid _ g,e⟩ ((d _).mpr ⟨b,k⟩)⟩

end IU13B2.Dyadic.InternalTree.Rise
