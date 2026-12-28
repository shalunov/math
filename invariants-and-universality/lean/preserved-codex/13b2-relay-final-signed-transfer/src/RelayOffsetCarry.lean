import RelayOffsetSlots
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

theorem lifted_pair (e : Inclusion V E) (p : V.obj) (x y : E.obj)
    (b : E.atPair (e.j p) x y) (u : ∀ t, V.mem t p → ∃ x v, t = V.ordered x v) :
    ∃ i v, V.atPair p i v ∧ e.j i = x ∧ e.j v = y := by
  obtain ⟨z,k,w⟩ := (e.members _ _).mp b
  obtain ⟨i,v,rfl⟩ := u z k
  rw [e.ordered] at w
  exact ⟨i,v,k,ordered_inj (M := E) w⟩

theorem lift_support (e : Inclusion V E) (t : e.j V.omegaTwo = E.omegaTwo)
    (h : graphCS V p) : graphCS E (e.j p) := by
  obtain ⟨u,g,X,r,b,m⟩ := h
  refine ⟨?_,?_,e.j X,?_,FirstTrace.lift_count e b,?_⟩
  · intro z k
    obtain ⟨y,d,rfl⟩ := (e.members _ _).mp k
    obtain ⟨x,v,rfl⟩ := u y d
    exact ⟨_,_,e.ordered _ _⟩
  · intro i v w k l
    obtain ⟨x,y,o,rfl,rfl⟩ := lifted_pair e p i v k u
    obtain ⟨a,b,r,d,rfl⟩ := lifted_pair e p _ w l u
    obtain rfl := e.inj _ _ d
    exact congrArg e.j (g _ _ _ o r)
  · intro z k
    obtain ⟨y,d,rfl⟩ := (e.members _ _).mp k
    rw [← t]
    exact (e.mem _ _).mpr (r _ d)
  rintro i ⟨v,k⟩
  obtain ⟨x,y,o,rfl,_⟩ := lifted_pair e p i v k u
  exact (e.mem _ _).mpr (m x ⟨y,o⟩)

theorem Offset.carry (d : Offset V a f) (e : Inclusion V E)
    (t : e.j V.omegaTwo = E.omegaTwo) (h : graphCS V p) (l : tailSlots V f p q) :
    tailSlots E (e.j f) (e.j p) (e.j q) := by
  have r := lift_map e d.map
  refine ⟨(lift_support e t (d.graph h l)).1,?_⟩
  intro x y
  rw [← t]
  constructor
  · intro k
    obtain ⟨i,v,b,rfl,rfl⟩ := lifted_pair e q x y k l.1
    obtain ⟨j,m⟩ := (l.2 _ _).mp b
    rw [map_at r ((e.graph _ _ _).mpr (d.map.2 _ j).2)]
    exact ⟨(e.mem _ _).mpr j,(e.graph _ _ _).mpr m⟩
  rintro ⟨b,k⟩
  obtain ⟨i,j,rfl⟩ := (e.members _ _).mp b
  rw [map_at r ((e.graph _ _ _).mpr (d.map.2 _ j).2)] at k
  obtain ⟨z,v,u,o,rfl⟩ := lifted_pair e p _ _ k h.1
  obtain rfl := e.inj _ _ o
  exact (e.graph _ _ _).mpr ((l.2 _ _).mpr ⟨j,u⟩)

end IU13B2.Dyadic.InternalTree.Loom
