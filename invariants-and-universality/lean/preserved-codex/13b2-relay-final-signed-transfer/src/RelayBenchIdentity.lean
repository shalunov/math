import RelayBenchPublish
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

variable {Y₂ π₂ T₂ L₂ X₂ P₂ Q₂ : E.obj} {W₂ : Stock E} {H₂ : Set E.obj}

theorem same_evaluation (d : ∀ x, V.mem x U → V.app f x = x)
    (e : Inclusion V E) (F : E.obj) (R A i : V.obj) (I : Set V.obj) (Z : Set E.obj) :
    raisedFilter V U A R i I E (localValue e F f) Z =
      raisedFilter V U A R i I E (localRead e F) Z := by
  apply congrArg (envelope V U A R)
  ext p
  simp only [Set.mem_ofPred_eq,activePoint]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun x =>
    exists_congr fun y => and_congr_right fun _ => and_congr_right fun m => ?_
  rw [localValue,collapsed,d _ m]
  rfl

def verifiedSection (V : ZFCModel.{0}) (Y π o z i A C R Z k F D : V.obj) :=
  ∃ H, InnerModel V Y H (strongLaws (jointRequests.map coreCut)) ∧ completeInside V Y H ∧
    V.mem π H ∧ readBench V H o z i A C R Z k F D

theorem verifiedSection.locate
    (m : localJoint V Y W X P Q T L) (a : openShelves V Y π)
    (b : verifiedSection V Y π V.omega V.empty i A C₀ R Z k F D) :
    ∃ H, StrongSection V Y H π (jointRequests.map coreCut) ∧ completeInside V Y H ∧
      readBench V H V.omega V.empty i A C₀ R Z k F D := by
  obtain ⟨H,x,c,y,r⟩ := b
  obtain ⟨_,s,_⟩ := a _ m.1.space
  exact ⟨H,⟨s.small,m.1.model,x,s.grid,y⟩,c,r⟩

end IU13B2.Dyadic.InternalTree.Loom
