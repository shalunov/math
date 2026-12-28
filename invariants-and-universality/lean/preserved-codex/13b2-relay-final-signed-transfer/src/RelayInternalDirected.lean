import RelayInternalConditions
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

theorem Diagram.write_generic (b : Diagram V π Y d r) (k : inColumn V d Y U D)
    (p : V.mem P V.omega) (l : V.mem L V.omega) (a : V.mem B V.omega)
    (g : LocalFilter V (V.app d P) (V.app d L) U (SetOf V (V.app d B))) :
    diagramGeneric V π r D P L B := by
  have index (x) (m : V.mem x (V.app d B)) := b.onto _ (b.transitive _ (b.list.2 _ a).1 x m)
  constructor
  · intro i v e
    obtain ⟨s,u⟩ := g.inside _ ((b.bit _ _ v a).mp e)
    exact ⟨(k.2 _).mpr ⟨v,s⟩,(b.bit _ _ v p).mpr u⟩
  · obtain ⟨x,j⟩ := g.inhabited
    obtain ⟨i,h,rfl⟩ := index _ j
    exact ⟨i,h,(b.bit _ _ h a).mpr j⟩
  · intro i j x y e t z
    obtain ⟨w,u⟩ := (k.2 _).mp y
    exact (b.bit _ _ w a).mpr (g.weak _ ((b.bit _ _ x a).mp e) _ u ((b.bit _ _ w p).mp t)
      ((b.edge l x w).mp z))
  · intro i j x y u v
    obtain ⟨q,s,t,w⟩ := g.directed _ ((b.bit _ _ x a).mp u) _ ((b.bit _ _ y a).mp v)
    obtain ⟨n,m,rfl⟩ := index _ s
    exact ⟨n,m,(b.bit _ _ m a).mpr s,(b.edge l m x).mpr t,(b.edge l m y).mpr w⟩
  intro i j z
  obtain ⟨x,u⟩ := (k.2 _).mp j
  obtain ⟨t,w,_,e⟩ := g.meets _ u ((b.dense p l x).mp z)
  obtain ⟨n,m,rfl⟩ := index _ w
  exact ⟨n,m,(b.bit _ _ m a).mpr w,(b.bit _ _ m x).mpr e⟩

theorem Diagram.read_generic (b : Diagram V π Y d r) (k : inColumn V d Y U D)
    (p : V.mem P V.omega) (l : V.mem L V.omega) (a : V.mem B V.omega)
    (g : diagramGeneric V π r D P L B) :
    LocalFilter V (V.app d P) (V.app d L) U (SetOf V (V.app d B)) := by
  have index (x) (m : V.mem x (V.app d B)) := b.onto _ (b.transitive _ (b.list.2 _ a).1 x m)
  have good (i) (n : V.mem i V.omega) (e : Bit V π r i B) :=
    ((k.2 _).mp (g.valid _ n e).1).2
  constructor
  · intro x j
    obtain ⟨i,h,rfl⟩ := index _ j
    have e := (b.bit _ _ h a).mpr j
    exact ⟨good _ h e,(b.bit _ _ h p).mp (g.valid _ h e).2⟩
  · obtain ⟨i,h,e⟩ := g.hits
    exact ⟨_,(b.bit _ _ h a).mp e⟩
  · intro x i y j v z
    obtain ⟨q,h,rfl⟩ := index _ i
    obtain ⟨t,m,rfl⟩ := b.onto _ (k.1 _ j)
    exact (b.bit _ _ m a).mp (g.weak _ _ h ((k.2 _).mpr ⟨m,j⟩) ((b.bit _ _ h a).mpr i)
      ((b.bit _ _ m p).mpr v) ((b.edge l h m).mpr z))
  · intro x i y j
    obtain ⟨q,h,rfl⟩ := index _ i
    obtain ⟨t,m,rfl⟩ := index _ j
    obtain ⟨n,u,e,v,w⟩ := g.joint _ _ h m ((b.bit _ _ h a).mpr i) ((b.bit _ _ m a).mpr j)
    exact ⟨_,(b.bit _ _ u a).mp e,(b.edge l u h).mp v,(b.edge l u m).mp w⟩
  intro x j z
  obtain ⟨i,m,rfl⟩ := b.onto _ (k.1 _ j)
  obtain ⟨n,u,e,t⟩ := g.dense _ ((k.2 _).mpr ⟨m,j⟩) ((b.dense p l m).mpr z)
  exact ⟨_,(b.bit _ _ u a).mp e,good _ u e,(b.bit _ _ u m).mp t⟩

end IU13B2.Dyadic.InternalTree.Loom
