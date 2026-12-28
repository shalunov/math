import RelayShelfRoster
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

def localJoint (V : ZFCModel.{0}) (Y : V.obj) (W : Stock V) (X P Q T L : V.obj) :=
  FirstTrace.Roster V Y X P ∧ Portion V Y W.Q Q ∧ V.mem Q Y ∧
    V.mem T Y ∧ V.mem L Y ∧ (∀ z, V.mem z T ↔ coupled V P Q z) ∧
    V.Rel T T L (StepBelow V V.omega (C V))

def masterJoint (V : ZFCModel.{0}) (Y : V.obj) (W : Stock V) (T L : V.obj) :=
  ∀ z, V.mem z T → ∃ w, IU11121.Forcing.Refines (tripleOrder W) w z ∧
    ∀ G, Generic (tripleOrder W) G → w ∈ G → z ∈ filtered V T G ∧
      LocalFilter V T L Y (filtered V T G) ∧
      ∀ E : ZFCModel.{0}, ∀ e : Inclusion V E, ∀ G₀, Visible e G₀ G →
        ∃ B, Visible e B (filtered V T G)

theorem completeInside.joint (c : completeInside V Y H)
    (s : StrongSection V Y H π (jointRequests.map coreCut)) (W : Stock V) :
    ∃ X P Q T L, localJoint V Y W X P Q T L ∧ masterJoint V Y W T L := by
  obtain ⟨X,P,Q,S,T,L,r,t,m,_,_,b,_,k⟩ := s.joint.2 W
  have u := s.outer.transitive _ s.inner.inside
  refine ⟨X,P,Q,T,L,⟨c.first s r,c.second s r t,u _ m,u _ b.stock,u _ b.order,b.points,b.edges⟩,?_⟩
  intro z h
  obtain ⟨p,_,x,_,rfl,_⟩ := (b.points z).mp h
  obtain ⟨_,_,_,_,_,l,i⟩ := k p x h
  refine ⟨_,l.2.2.2.1,?_⟩
  intro G g n
  obtain ⟨j,d,v⟩ := i G g n
  exact ⟨j,c.expand s.inner.transitive s.outer.transitive s.inner.inside b.stock d,v⟩

noncomputable def shelfLaws := closedLaws (jointRequests.map coreCut)

theorem freePrefix.joint [Countable V.obj] (h : freePrefix V U P L shelfLaws)
    (M : Presentation O) (g : Generic O G) (d : Grid V π) (m : V.mem π U) :
    let e := checkInclusion M g
    let E := extension M g
    ∀ F, LocalFilter E (e.j P) (e.j L) (e.j U) (SetOf E F) →
      ∃ Y, forcingPair E (e.j U) Y (e.j P) (e.j L) F ∧ Count E Y ∧
        FirstTrace.Fragment E Y ∧ ∀ W : Stock E, ∃ X P Q T L,
          localJoint E Y W X P Q T L ∧ masterJoint E Y W T L := by
  intro e E F i
  obtain ⟨Y,a,b,c,p⟩ := h.sections M g d m F i
  obtain ⟨_,s,k,_⟩ := p [] (by simp)
  exact ⟨Y,a,b,c,k.joint s⟩

end IU13B2.Dyadic.InternalTree.Loom
