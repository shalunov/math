import IU13BPriorAuthentic

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable {U₀ ρ₀ f₀ f' u' g' z' C' h : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (sys : System V P' L' T' D' φ ψ)
    (s₀ : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (m₀ : Mounted s₀ X₁ Y₁ U₁ H₁)

def WithCone (Rel : Set V.obj → Set V.obj → Prop) (c : V.obj) (Z F : Set V.obj) :=
  Rel Z F ∧ c ∈ Z

theorem anchor (le : Refines Ω c p) (op : Opens Ω A₀ Rel c) (live : Insists Ω A₀ Rel c) :
    Opens Ω A₀ (WithCone Rel c) p ∧ Insists Ω A₀ (WithCone Rel c) p := by
  obtain ⟨x,h,u⟩ := op
  constructor
  · refine ⟨x,h,?_⟩
    intro F g m
    obtain ⟨G,k,y,v⟩ := u g m
    exact ⟨G,k,k.weaker _ y _ le,v,y⟩
  intro Z F z _ g r x m
  obtain ⟨q,hq,l,front⟩ := live z r.2 g r.1 x m
  refine ⟨q,hq,l.trans le,?_⟩
  intro Y f n
  obtain ⟨D,r',m',h'⟩ := front f n
  exact ⟨D,r',m',h',f.weaker _ n _ l⟩

theorem restrict_join [Countable V.obj]
    (h : Joins Ω Ω' A₀ (WithCone Rel c) Q R p l) : Joins Ω Ω' A₀ Rel Q R c l := by
  obtain ⟨x,m,k⟩ := h
  obtain ⟨G,g,xg⟩ := IU11121.Forcing.generate Ω m.1
  obtain ⟨_,_,⟨_,cg⟩,_⟩ := k g xg
  obtain ⟨y,_,yx,yc⟩ := g.directed _ xg _ cg
  refine ⟨y,yc,?_⟩
  intro Y z n
  obtain ⟨F,f,⟨t,_⟩,u⟩ := k z (z.weaker _ n _ yx)
  exact ⟨F,f,t,u⟩

end IU13B1.Prior
