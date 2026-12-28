import RiseDenseSize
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


theorem restricted_order (o : OrderOn V P L) (d : DenseOn V P L X) : OrderOn V X L :=
  ⟨fun _ i => o.refl _ (d.1 _ i),fun _ _ _ i j k =>
    o.transitive _ _ _ (d.1 _ i) (d.1 _ j) (d.1 _ k)⟩

def Up (V : ZFCModel.{0}) (P L : V.obj) (G : Set V.obj) : Set V.obj :=
  {p | V.mem p P ∧ ∃ x ∈ G, V.atPair L x p}

theorem dense_up (o : OrderOn V P L) (d : DenseOn V P L X)
    (h : Generic (internalOrder (restricted_order o d)) G) :
    Generic (internalOrder o) (Up V P L G) ∧ segment V (Up V P L G) X = G := by
  have j := (meeting_iff _).mp h
  have inc (x) (m : x ∈ G) : x ∈ Up V P L G :=
    ⟨d.1 _ (h.valid _ m),_,m,o.refl _ (d.1 _ (h.valid _ m))⟩
  obtain ⟨p,t⟩ := h.nonempty
  refine ⟨(meeting_iff _).mpr ⟨fun _ m => m.1,⟨_,inc _ t⟩,?_,?_,?_⟩,?_⟩
  · rintro x y ⟨m,r,b,w⟩ u v
    exact ⟨u,r,b,o.transitive _ _ _ (d.1 _ (h.valid _ b)) m u w v⟩
  · rintro x y ⟨m,r,b,w⟩ ⟨n,s,c,v⟩
    obtain ⟨z,a,i,l⟩ := j.directed _ _ b c
    exact ⟨z,inc _ a,o.transitive _ _ _ (d.1 _ (j.inside _ a)) (d.1 _ (j.inside _ b)) m i w,
      o.transitive _ _ _ (d.1 _ (j.inside _ a)) (d.1 _ (j.inside _ c)) n l v⟩
  · intro D u
    obtain ⟨B,l⟩ := V.cut X (push L (V.env D)) (fun s =>
      ∃ t, V.mem t (s 2) ∧ V.atPair (s 1) (s 0) t) (by int16410)
    change ∀ x, V.mem x B ↔ V.mem x X ∧ ∃ t, V.mem t D ∧ V.atPair L x t at l
    obtain ⟨x,i,g⟩ := j.meets B ⟨fun _ m => ((l _).mp m).1,by
      intro q r
      obtain ⟨z,s,b⟩ := u.2 _ (d.1 _ r)
      obtain ⟨y,k,w⟩ := d.2 _ (u.1 _ s)
      exact ⟨y,(l _).mpr ⟨k,z,s,w⟩,o.transitive _ _ _ (d.1 _ k) (u.1 _ s) (d.1 _ r) w b⟩⟩
    obtain ⟨z,s,b⟩ := ((l _).mp i).2
    exact ⟨_,s,u.1 _ s,_,g,b⟩
  ext x
  exact ⟨by rintro ⟨⟨_,_,b,w⟩,i⟩; exact j.weak _ _ b i w,fun m => ⟨inc _ m,h.valid _ m⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
