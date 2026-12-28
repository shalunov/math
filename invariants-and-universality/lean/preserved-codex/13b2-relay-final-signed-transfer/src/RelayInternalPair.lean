import RelayInternalOrderCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem forcingDiagram.read (h : forcingDiagram V π r D P L B c) :
    ∃ U Y d, Diagram V π Y d r ∧ inColumn V d Y U D ∧
      forcingPair V U Y (V.app d P) (V.app d L) (V.app d B) := by
  obtain ⟨Y,d,_,b⟩ := readback_diagram h.founded h.real h.congruent
  obtain ⟨U,t,_,k⟩ := b.subdomain h.column
  obtain ⟨p,m⟩ := (k.2 _).mp h.carrier
  obtain ⟨l,n⟩ := (k.2 _).mp h.order
  exact ⟨U,Y,d,b,k,t,b.transitive,k.1,m,n,(b.list.2 _ h.filter).1,
    (b.order_iff p l).mp h.laws,b.read_generic k p l h.filter h.generic,
    b.read_table t k h.filter h.values⟩

theorem forcingPair.write (h : forcingPair V U Y P L B)
    (g : Grid V π) (b : Diagram V π Y d r) :
    ∃ D p l i c, forcingDiagram V π r D p l i c ∧ inColumn V d Y U D ∧
      V.app d p = P ∧ V.app d l = L ∧ V.app d i = B := by
  obtain ⟨D,_,k⟩ := b.column h.sub
  obtain ⟨p,m,rfl⟩ := b.onto _ (h.sub _ h.carrier)
  obtain ⟨l,n,rfl⟩ := b.onto _ (h.sub _ h.order)
  obtain ⟨i,a,rfl⟩ := b.onto _ h.filter
  obtain ⟨c,t⟩ := b.write_table g h.ground k a h.values
  exact ⟨D,p,l,i,c,⟨b.encoding,b.congruent,b.wellFounded,b.down h.ground k,
    (k.2 _).mpr ⟨m,h.carrier⟩,(k.2 _).mpr ⟨n,h.order⟩,a,(b.order_iff m n).mpr h.laws,
    b.write_generic k m n a h.generic,t⟩,k,rfl,rfl,rfl⟩

theorem SampleExtension.pair (h : SampleExtension M (requestNames V l) forms X A U f B Y G)
    (i : V.mem N A) (n : genericLabel V M.carrier N) :
    forcingPair V U Y (V.app f M.carrier) (V.app f M.edges) B := by
  have j := h.hull.c.maps.1.2
  have m := h.parameter i
  rw [h.label i n] at m
  have e : SetOf V B = ownFilter V A f G := by
    ext z
    refine (h.visible z).trans ?_
    exact ⟨fun ⟨_,a,t⟩ => (show _ = z from t) ▸ a,fun a => ⟨z,a,rfl⟩⟩
  exact ⟨h.hull.c.transitive,h.transitive,h.old,(j _ h.elect.hasP).1,(j _ h.elect.hasL).1,
    m,h.order,e.symm ▸ h.generic,h.range⟩

end IU13B2.Dyadic.InternalTree.Loom
