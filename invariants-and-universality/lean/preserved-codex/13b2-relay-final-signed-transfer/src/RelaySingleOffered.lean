import RelaySingleCatalog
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


theorem localJoint.valid (m : localJoint V Y W X P Q T L) (a : openShelves V Y π)
    (k : validAll V Y V.omega V.empty p) : V.mem p T :=
  (local_valid m.1 m.2.1 (m.domain a)).mp (k _ m.1.space (real_part m.1))

theorem localJoint.dense (m : localJoint V Y W X P Q T L) (a : openShelves V Y π)
    (d : denseHere V Y V.omega V.empty D) : DenseOn V T L D := by
  obtain ⟨i,r⟩ := d _ m.1.space (real_part m.1)
  have z := m.domain a
  have h : V.sub D T := fun _ j => (local_valid m.1 m.2.1 z).mp (i _ j)
  refine ⟨h,?_⟩
  intro x j
  obtain ⟨y,n,b⟩ := r _ (m.1.model.transitive _ z.stock _ j)
    ((local_valid m.1 m.2.1 z).mpr j)
  exact ⟨y,n,(m.coupling a (h _ n) j).mp b⟩

theorem localJoint.compatible (m : localJoint V Y W X P Q T L) (a : openShelves V Y π)
    (g : LocalFilter V T L Y G) (p₀ : p ∈ G) (q₀ : q ∈ G) :
    compatibleHere V Y V.omega V.empty p q := by
  obtain ⟨r,i,j,k⟩ := g.directed _ p₀ _ q₀
  have h := g.inside _ i
  exact ⟨_,m.1.space,real_part m.1,r,h.1,(local_valid m.1 m.2.1 (m.domain a)).mpr h.2,
    (m.coupling a h.2 (g.inside _ p₀).2).mpr j,
    (m.coupling a h.2 (g.inside _ q₀).2).mpr k⟩

end IU13B2.Dyadic.InternalTree.Loom
