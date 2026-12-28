import RelayBenchLevels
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


theorem localJoint.raiseDense (m : localJoint V Y W X P Q T L) (a : openShelves V Y π)
    (s : StrongSection V Y H π (jointRequests.map coreCut)) (c : completeInside V Y H)
    (z : denseHere V H V.omega V.empty D) : denseHere V Y V.omega V.empty D := by
  obtain ⟨r,q,_,b⟩ := m.at_shelf s c
  have d := little_dense s.basis r q b z
  intro X' i y
  obtain rfl := unique_real_part s.outer.transitive m.1 i y
  refine ⟨fun _ i => (local_valid m.1 m.2.1 (m.domain a)).mpr (d.1 _ i),?_⟩
  intro x _ t
  have x₀ := (local_valid m.1 m.2.1 (m.domain a)).mp t
  obtain ⟨w,u,j⟩ := d.2 _ x₀
  exact ⟨w,u,(m.coupling a (d.1 _ u) x₀).mpr j⟩

theorem localJoint.lowerCommon (m : localJoint V Y W X P Q T L) (a : openShelves V Y π)
    (s : StrongSection V Y H π (jointRequests.map coreCut)) (c : completeInside V Y H)
    (f : compatibleHere V Y V.omega V.empty p q) :
    compatibleHere V H V.omega V.empty p q := by
  obtain ⟨r,v,_,b⟩ := m.at_shelf s c
  obtain ⟨X',i,y,z,_,k,h,g⟩ := f
  obtain rfl := unique_real_part s.outer.transitive m.1 i y
  have n := (local_valid m.1 m.2.1 (m.domain a)).mp k
  exact ⟨_,r.space,real_part r,_,s.inner.transitive _ b.stock _ n,
    (local_valid r v b).mpr n,h,g⟩

end IU13B2.Dyadic.InternalTree.Loom
