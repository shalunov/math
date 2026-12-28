import ShuttleHeight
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

theorem support_graph_bound (it : Iteration V P L T D₀) (m : V.mem p P) :
    Count V p := by
  obtain ⟨S,c,_,h⟩ := it.supports _ m
  obtain ⟨R,r⟩ := V.relate p S (V.env p) (fun s => ∃ v, s 0 = V.ordered (s 1) v) (by int16410)
  change V.Rel p S R (fun x y => ∃ v, x = V.ordered y v) at r
  obtain ⟨u,i,_⟩ := ((it.conditions _).mp m).1
  apply ZFCModel.trans _ c
  apply disjoint_codes r
  · intro z k
    obtain ⟨x,v,rfl⟩ := u _ k
    exact ⟨x,(h _).mp ⟨v,k⟩,v,rfl⟩
  rintro _ _ x b d _ ⟨v,rfl⟩ ⟨w,rfl⟩
  exact congrArg _ (i _ _ _ b d)

theorem packet_in (c : Collapse V H A U f forms) (it : Iteration V P L T D₀)
    (m : V.mem p P) (a : V.mem p A) (i : V.atPair p x y) :
    V.mem x A ∧ V.mem y A :=
  c.unpack (c.hull.elements _ a (support_graph_bound it m) _ i)

theorem unpack_packet (c : Collapse V H A U f forms)
    (p₀ : V.mem p A) (d : V.atPair (V.app f p) x y) :
    ∃ a b, V.mem a A ∧ V.mem b A ∧ V.atPair p a b ∧ V.app f a = x ∧ V.app f b = y := by
  obtain ⟨i,j⟩ := Fragment.components c.transitive
    (c.transitive _ (c.maps.1.2 _ p₀).1 _ d)
  obtain ⟨a,m,rfl⟩ := c.maps.2 _ i
  obtain ⟨b,n,rfl⟩ := c.maps.2 _ j
  exact ⟨a,b,m,n,(c.graph_entry p₀ m n).mp d,rfl,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
