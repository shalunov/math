import RelayPatternNetwork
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

variable {r t : GraphReader V}

theorem sameMachine.above (a : sameMachine V J r t) (e : Inclusion V E) :
    sameMachine E (e.j J) (moveReader e r) (moveReader e t) := by
  refine ⟨⟨congrArg e.j a.grid,congrArg e.j a.index,congrArg e.j a.dense,
    congrArg e.j a.reply,congrArg e.j a.domain,congrArg e.j a.edges,
    congrArg e.j a.bits,congrArg e.j a.start,congrArg e.j a.tags,congrArg e.j a.zero⟩,?_,?_,?_,?_⟩
  · intro i k
    obtain ⟨x,h,rfl⟩ := (digit e _).mp k
    exact (e.mem _ _).trans ((a.nodes x h).trans (e.mem _ _).symm)
  · intro i j k l
    obtain ⟨x,h,rfl⟩ := (digit e _).mp k
    obtain ⟨y,u,rfl⟩ := (digit e _).mp l
    exact (e.graph _ _ _).trans ((a.wires x y h u).trans (e.graph _ _ _).symm)
  · intro i j k m i' j' k' m'
    obtain ⟨x,h,rfl⟩ := (digit e _).mp i'
    obtain ⟨y,u,rfl⟩ := (digit e _).mp j'
    obtain ⟨z,v,rfl⟩ := (digit e _).mp k'
    obtain ⟨w,s,rfl⟩ := (digit e _).mp m'
    exact (wire_up e _ _ _ _ _).trans ((a.labels x y z w h u v s).trans (wire_up e _ _ _ _ _).symm)
  intro i j k l
  obtain ⟨x,h,rfl⟩ := (digit e _).mp k
  obtain ⟨y,u,rfl⟩ := (e.members _ _).mp l
  exact (e.graph _ _ _).trans ((a.listing x y h u).trans (e.graph _ _ _).symm)

end IU13B2.Dyadic.InternalTree.Loom
