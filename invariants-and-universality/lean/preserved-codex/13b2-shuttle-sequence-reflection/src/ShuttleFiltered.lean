import ShuttleForks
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

theorem local_hits (o : OrderOn V P L) (m : Reading.Master V P L A q)
    (g : Generic (internalOrder o) G) (l : q ∈ G) : Hits V P L A G := by
  let M := Cross.graph o
  have w := Reading.master_hits M ((master_graph o M).mpr m) g l
  intro D v d
  apply w _ v
  refine ⟨fun _ h => (M.valid _).mpr (d.1 _ h),?_⟩
  intro y b
  obtain ⟨z,s,r⟩ := d.2 _ ((M.valid _).mp b)
  exact ⟨_,s,(M.edge _ _).mpr ⟨d.1 _ s,(M.valid _).mp b,r⟩⟩

theorem local_down (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownApp ∈ forms) (d : ownDense ∈ forms) (i : V.mem P A) (j : V.mem L A)
    (k : testMap V P L X v) (b : V.mem v A)
    (o : OrderOn V P L) (m : Reading.Master V P L A q)
    (g : Generic (internalOrder o) G) (l : q ∈ G) :
    LocalFilter V (V.app f P) (V.app f L) U (ownFilter V A f G) := by
  have hit := local_hits o m g l
  obtain ⟨x,u,y,_⟩ := hit _ i ⟨fun _ z => z,fun _ z => ⟨_,z,o.refl _ z⟩⟩
  apply (own_local c h d i j).mpr
  refine ⟨fun _ w => ⟨w.1,g.valid _ w.2⟩,⟨x,y,u⟩,fun _ w _ s t r =>
    ⟨s,g.weaker _ w.2 _ ⟨g.valid _ w.2,t,r⟩⟩,?_,?_⟩
  · intro x l₀ y l₁
    have t := g.valid _ l₀.2
    have t' := g.valid _ l₁.2
    have e := k.2.2 _ _ t t'
    have r := app_down c h a k.2.1 b (c.hull.pairs _ _ l₀.1 l₁.1)
      ((k.1 _).mpr ⟨x,y,t,t',rfl⟩)
    obtain ⟨z,s,t₁,v₁⟩ := hit _ r (Reading.fork_dense o e)
    refine ⟨z,⟨t₁,s⟩,((e _).mp v₁).2.resolve_right ?_⟩
    intro n
    obtain ⟨_,w,m₀,m₁⟩ := g.directed _ l₀.2 _ l₁.2
    obtain ⟨_,w₀,h₀,h₁⟩ := g.directed _ s _ w
    exact n ⟨_,g.valid _ w₀,h₀.2.2,(h₁.trans m₀).2.2,(h₁.trans m₁).2.2⟩
  intro D r t
  obtain ⟨z,s,v₀,y₀⟩ := hit _ r t
  exact ⟨_,⟨v₀,s⟩,v₀,y₀⟩

end IU13B2.Dyadic.InternalTree.Loom
