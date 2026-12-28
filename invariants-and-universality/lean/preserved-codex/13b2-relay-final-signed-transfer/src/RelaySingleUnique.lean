import RelaySingleFrequent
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


variable {P₀ T₀ L₀ : V.obj}
theorem localJoint.equal (m : localJoint V Y W X P Q T L)
    (n : localJoint V Y W X₁ P₀ Q₀ T₀ L₀) :
    X = X₁ ∧ P = P₀ ∧ Q = Q₀ ∧ T = T₀ ∧ L = L₀ := by
  have e := V.laws.ext _ _ fun x => (m.1.points x).trans (n.1.points x).symm
  subst X₁
  have f := V.laws.ext _ _ fun x => (m.1.entries x).trans (n.1.entries x).symm
  subst P₀
  have h := V.laws.ext _ _ fun x => (m.2.1 x).trans (n.2.1 x).symm
  subst Q₀
  have i := V.laws.ext _ _ fun x =>
    (m.2.2.2.2.2.1 x).trans (n.2.2.2.2.2.1 x).symm
  subst T₀
  exact ⟨rfl,rfl,rfl,rfl,rel_ext m.2.2.2.2.2.2 n.2.2.2.2.2.2⟩

def openShelves (V : ZFCModel.{0}) (Y π : V.obj) :=
  ∀ D, V.mem D Y → ∃ H, StrongSection V Y H π (jointRequests.map coreCut) ∧
    completeInside V Y H ∧ V.mem D H

theorem localJoint.at_shelf (m : localJoint V Y W X P Q T L)
    (s : StrongSection V Y H π (jointRequests.map coreCut)) (c : completeInside V Y H) :
    FirstTrace.Roster V H X P ∧ Portion V H W.Q Q ∧ V.mem Q H ∧ TripleDomain V H P Q T L := by
  obtain ⟨X',P',Q',_,T',L',r,t,j,_,_,z,_⟩ := s.joint.2 W
  have u := s.outer.transitive _ s.inner.inside
  have k : localJoint V Y W X' P' Q' T' L' := ⟨c.first s r,c.second s r t,u _ j,
    u _ z.stock,u _ z.order,z.points,z.edges⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := m.equal k
  exact ⟨r,t,j,z⟩

end IU13B2.Dyadic.InternalTree.Loom
