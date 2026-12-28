import RiseDenseFilter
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

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


theorem dense_below (o : OrderOn V P L) (d : DenseOn V P L X)
    (g : Generic (internalOrder o) G) (m : p ∈ G) :
    ∃ x ∈ segment V G X, V.atPair L x p := by
  obtain ⟨B,b⟩ := V.cut X (push L (V.env p))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x X ∧ V.atPair L x p at b
  obtain ⟨r,n,h|h⟩ := g.ground B
  · exact ⟨r,⟨n,((b _).mp h).1⟩,((b _).mp h).2⟩
  obtain ⟨s,i,z,w⟩ := g.directed _ n _ m
  obtain ⟨y,k,l⟩ := d.2 _ (g.valid _ i)
  exact (h _ ⟨d.1 _ k,g.valid _ n,o.transitive _ _ _ (d.1 _ k) (g.valid _ i)
    (g.valid _ n) l z.2.2⟩ ((b _).mpr ⟨k,o.transitive _ _ _ (d.1 _ k) (g.valid _ i)
    (g.valid _ m) l w.2.2⟩)).elim

theorem dense_segment (o : OrderOn V P L) (d : DenseOn V P L X)
    (g : Generic (internalOrder o) G) :
    Generic (internalOrder (restricted_order o d)) (segment V G X) ∧ Up V P L (segment V G X) = G := by
  have j := (meeting_iff _).mp g
  obtain ⟨p,m,b⟩ := j.meets _ d
  refine ⟨(meeting_iff _).mpr ⟨fun _ m => m.2,⟨p,b,m⟩,?_,?_,?_⟩,?_⟩
  · exact fun _ _ h i l => ⟨j.weak _ _ h.1 (d.1 _ i) l,i⟩
  · intro x y i k
    obtain ⟨s,z,u,v⟩ := j.directed _ _ i.1 k.1
    obtain ⟨q,w,r⟩ := dense_below o d g z
    exact ⟨q,w,o.transitive _ _ _ (d.1 _ w.2) (j.inside _ z) (d.1 _ i.2) r u,
      o.transitive _ _ _ (d.1 _ w.2) (j.inside _ z) (d.1 _ k.2) r v⟩
  · intro B h
    obtain ⟨x,k,v⟩ := j.meets B ⟨fun _ i => d.1 _ (h.1 _ i),by
      intro x i
      obtain ⟨y,b,w⟩ := d.2 _ i
      obtain ⟨z,r,t⟩ := h.2 _ b
      exact ⟨z,r,o.transitive _ _ _ (d.1 _ (h.1 _ r)) (d.1 _ b) i t w⟩⟩
    exact ⟨_,k,v,h.1 _ k⟩
  ext x
  exact ⟨by rintro ⟨i,_,w,l⟩; exact j.weak _ _ w.1 i l,fun i => ⟨g.valid _ i,dense_below o d g i⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
