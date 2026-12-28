import ShuttleValid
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem own_extends (c : Collapse V H A U f forms)
    (b : ClosedPrefixes V A) (m : V.mem D₀ A) (p₀ : V.mem p A)
    (a₀ : V.mem a A) (x₀ : V.mem x A) (y₀ : V.mem y A) :
    extendsAt V (V.app f D₀) (V.app f p) (V.app f a) (V.app f x) (V.app f y) ↔
      extendsAt V D₀ p a x y := by
  have k := c.hull.pairs _ _ x₀ y₀
  have l := c.hull.pairs _ _ a₀ k
  unfold extendsAt
  refine or_congr ⟨c.injective _ _ x₀ y₀,congrArg _⟩ ?_
  obtain ⟨r,h⟩ := prefix_exists V p a
  have i := b _ _ _ p₀ a₀ h
  have y := own_prefix c p₀ a₀ i h
  have j := c.graph_entry m i l
  rw [c.ordered l,c.ordered k] at j
  constructor
  · rintro ⟨_,g,t⟩
    obtain rfl := eq_pre g y
    exact ⟨r,h,j.mp t⟩
  rintro ⟨_,g,t⟩
  obtain rfl := eq_pre g h
  exact ⟨_,y,j.mpr t⟩

theorem own_below (c : Collapse V H A U f forms) (it : Iteration V P L T D₀)
    (b : ClosedPrefixes V A) (m : V.mem D₀ A) (l : V.mem L A) (n : V.mem P A)
    (i : V.mem p (V.app f P)) (j : V.mem q (V.app f P)) :
    V.atPair (V.app f L) p q ↔ below V (V.app f D₀) p q := by
  obtain ⟨x,x₀,h,rfl⟩ := (c.graph.image n).mp i
  obtain ⟨y,y₀,k,rfl⟩ := (c.graph.image n).mp j
  rw [c.graph_entry l x₀ y₀,it.order _ _ h k]
  constructor
  · intro t a z d
    obtain ⟨u,v,u₀,v₀,w,rfl,rfl⟩ := unpack_packet c y₀ d
    obtain ⟨r,o,e⟩ := t _ _ w
    have r₀ := (packet_in c it h x₀ o).2
    exact ⟨_,(c.graph_entry x₀ u₀ r₀).mpr o,(own_extends c b m x₀ u₀ r₀ v₀).mpr e⟩
  intro t a z d
  obtain ⟨a₀,z₀⟩ := packet_in c it k y₀ d
  obtain ⟨r,o,e⟩ := t _ _ ((c.graph_entry y₀ a₀ z₀).mpr d)
  obtain ⟨u,v,u₀,v₀,w,l,rfl⟩ := unpack_packet c x₀ o
  obtain rfl := c.injective _ _ u₀ a₀ l
  exact ⟨v,w,(own_extends c b m x₀ u₀ v₀ z₀).mp e⟩

end IU13B2.Dyadic.InternalTree.Loom
