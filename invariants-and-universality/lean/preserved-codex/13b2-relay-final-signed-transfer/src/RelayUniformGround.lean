import RelayUniformLink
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

open IU11121.Hull

theorem columnLink.ground (h : columnLink V π r D s T f)
    (b : Diagram V π Y d r) (b' : Diagram V π X g s)
    (a : downwardClosed V π r D) (a' : downwardClosed V π s T)
    (k : inColumn V d Y U D) (k' : inColumn V g X A T) : U = A := by
  have e := fun {i j} m n u => h.agree (i := i) (j := j) b b' a a' m n u
  apply V.laws.ext
  intro x
  constructor
  · intro m
    obtain ⟨i,u,rfl⟩ := b.onto _ (k.1 _ m)
    have i' := (k.2 _).mpr ⟨u,m⟩
    obtain ⟨j,n,t⟩ := h.forward _ i'
    rw [e i' n t]
    exact ((k'.2 _).mp n).2
  intro m
  obtain ⟨j,u,rfl⟩ := b'.onto _ (k'.1 _ m)
  have j' := (k'.2 _).mpr ⟨u,m⟩
  obtain ⟨i,n,t⟩ := h.backward _ j'
  rw [←e n j' t]
  exact ((k.2 _).mp n).2

structure nextDiagram (V : ZFCModel.{0}) (π r D s T P L B c f : V.obj) : Prop where
  real : V.mem s (C V)
  congruent : congruentRows V π s
  column : downwardClosed V π s T
  carrier : V.mem P T
  order : V.mem L T
  filter : V.mem B V.omega
  laws : codeOrder V π s P L
  generic : diagramGeneric V π s T P L B
  values : valueTable V π s T B c
  link : columnLink V π r D s T f
  descends : tableDrop V π s T B

theorem nextDiagram.force (h : nextDiagram V π r D s T P L B c f)
    (w : wellFoundedDiagram V π r) (a : V.mem D (C V)) :
    forcingDiagram V π s T P L B c :=
  ⟨h.real,h.congruent,h.values.founded (h.link.founded w a) h.descends,
    h.column,h.carrier,h.order,h.filter,h.laws,h.generic,h.values⟩

end IU13B2.Dyadic.InternalTree.Loom
