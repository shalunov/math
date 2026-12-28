import RelayPressObstruction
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

open IU13B1.Reflection

theorem club_fiber_pair (b : Bank13B2.Club V B) (c : Bank13B2.Club V C₀) :
    ∃ S, Stationary V S ∧ ∀ a, V.mem a S →
      V.mem a B ∧ V.mem a C₀ ∧ V.Cofinality V.omegaOne a := by
  obtain ⟨_,d⟩ := V.relate V.omegaTwo V.omegaTwo (V.env B)
    (fun s => V.mem (s 1) (s 2) ∧ V.mem (s 0) (s 1)) (by int16410)
  obtain ⟨f,m,o⟩ := select d (by
    intro a i
    obtain ⟨z,l,k⟩ := b.unb _ i
    exact ⟨z,b.sub _ l,l,k⟩)
  obtain ⟨A,u,l,p⟩ := joint_club c m
  obtain ⟨S,v,w⟩ := club_fiber u
  refine ⟨_,v,?_⟩
  intro a i
  obtain ⟨j,h⟩ := w a i
  refine ⟨b.closed _ (v.1 _ i) ⟨⟨_,(h.2.1.choose_spec.1.2 _ V.laws.omegaOne_spec.2.1).1⟩,?_⟩,l _ j,h⟩
  intro x t
  have y := V.laws.omegaTwo_spec.1.1.1 _ (v.1 _ i) _ t
  exact ⟨_,(o _ y).1,p _ j _ _ t (m.2 _ y).2,(o _ y).2⟩

variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

def rowDenial (V : ZFCModel.{0}) (A D π i : V.obj) (l : List Formula) :=
  ∀ z, V.mem z (V.app D i) → ¬ representsAt V A D π l i z

theorem ActualRows.obstruction (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    (i : Grid V π) (b : Bank13B2.Club V B)
    {A : (extension M₁ g₁).obj} (u : ¬ fixedSigns (extension M₁ g₁) A l) :
    let E := extension M₁ g₁
    let v := checkInclusion M₁ g₁
    ∃ S, Stationary E S ∧ ∀ a, E.mem a S → rowDenial E A D₁ (v.j π) a l ∧
      ∃ z, V.mem z B ∧ V.Cofinality V.omegaOne z ∧ v.j z = a := by
  intro E v
  obtain ⟨X,x,w⟩ := (t.pressing hc (grid_up i v) l).resolve_left u
  have e := IU13B1.Dom.club_image v (club_iff.mpr b)
  rw [show v.j V.omegaTwo = _ from full_omega_two sys hc M₁ g₁] at e
  obtain ⟨S,m,q⟩ := club_fiber_pair x (club_iff.mp e)
  refine ⟨S,m,?_⟩
  intro a p
  obtain ⟨j,k,cf⟩ := q a p
  obtain ⟨z,n,rfl⟩ := (v.members _ _).mp k
  exact ⟨w _ j cf,z,n,cof_from_above v (b.sub _ n) (full_omega_one sys M₁ g₁) cf,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
