import RelayInternalValueTruth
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

structure codeOrder (V : ZFCModel.{0}) (π r P L : V.obj) : Prop where
  refl : ∀ i, V.mem i V.omega → Bit V π r i P → diagramEdge V π r L i i
  trans : ∀ i j k, V.mem i V.omega → V.mem j V.omega → V.mem k V.omega →
    Bit V π r i P → Bit V π r j P → Bit V π r k P → diagramEdge V π r L i j →
    diagramEdge V π r L j k → diagramEdge V π r L i k

theorem Diagram.order_iff (b : Diagram V π Y d r) (p : V.mem P V.omega) (l : V.mem L V.omega) :
    codeOrder V π r P L ↔ OrderOn V (V.app d P) (V.app d L) := by
  have index (x) (m : V.mem x (V.app d P)) := b.onto _ (b.transitive _ (b.list.2 _ p).1 x m)
  constructor
  · intro g
    constructor
    · intro x a
      obtain ⟨i,u,rfl⟩ := index x a
      exact (b.edge l u u).mp (g.refl _ u ((b.bit _ _ u p).mpr a))
    intro x y z i j k a v
    obtain ⟨_,m,rfl⟩ := index x i
    obtain ⟨_,n,rfl⟩ := index y j
    obtain ⟨_,q,rfl⟩ := index z k
    exact (b.edge l m q).mp (g.trans _ _ _ m n q ((b.bit _ _ m p).mpr i)
      ((b.bit _ _ n p).mpr j) ((b.bit _ _ q p).mpr k) ((b.edge l m n).mpr a) ((b.edge l n q).mpr v))
  intro g
  constructor
  · intro i m a
    exact (b.edge l m m).mpr (g.refl _ ((b.bit _ _ m p).mp a))
  intro i j k m n o a v w t u
  exact (b.edge l m o).mpr (g.transitive _ _ _ ((b.bit _ _ m p).mp a)
    ((b.bit _ _ n p).mp v) ((b.bit _ _ o p).mp w) ((b.edge l m n).mp t) ((b.edge l n o).mp u))

structure forcingDiagram (V : ZFCModel.{0}) (π r D P L B c : V.obj) : Prop where
  real : V.mem r (C V)
  congruent : congruentRows V π r
  founded : wellFoundedDiagram V π r
  column : downwardClosed V π r D
  carrier : V.mem P D
  order : V.mem L D
  filter : V.mem B V.omega
  laws : codeOrder V π r P L
  generic : diagramGeneric V π r D P L B
  values : valueTable V π r D B c

structure forcingPair (V : ZFCModel.{0}) (U Y P L B : V.obj) : Prop where
  ground : V.isTrans U
  extension : V.isTrans Y
  sub : V.sub U Y
  carrier : V.mem P U
  order : V.mem L U
  filter : V.mem B Y
  laws : OrderOn V P L
  generic : LocalFilter V P L U (SetOf V B)
  values : entireRange V U B Y

end IU13B2.Dyadic.InternalTree.Loom
