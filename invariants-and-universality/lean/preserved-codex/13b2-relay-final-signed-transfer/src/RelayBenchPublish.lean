import RelayBenchOver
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

def oldSupply (V : ZFCModel.{0}) (U C H : V.obj) :=
  V.mem H U ∧ V.isTrans H ∧ V.mem C H ∧ ∀ D, V.mem D U → V.sub D C → V.mem D H

theorem Serviced.restrictions (h : Serviced V U J B R) (m : V.mem i J)
    (l : Cut V B (V.succ i) C₀)
    (j : oldSupply V U C₀ H) :
    ∀ p, V.mem p C₀ → ∀ x, Bank13B2.Prefix V p i x → V.mem x H := by
  intro p p₀ x y
  have u := (h.project.project m ((l _).mp p₀).1 y).1
  have z : early V x (V.succ i) := fun _ v => (V.mem_succ _ _).mpr (.inl (prefix_early y _ v))
  exact j.2.1 _ j.2.2.1 _ ((l _).mpr ⟨u,z⟩)

theorem Serviced.recover (h : Serviced V U J B R) (i₀ : V.mem i J)
    (l : Cut V B (V.succ i) C₀)
    (v : Visible e G₀ I) (j : oldSupply V U C₀ H)
    (m : localJoint E Y₂ W₂ X₂ P₂ Q₂ T₂ L₂) (a : openShelves E Y₂ π₂)
    {D₂ : E.obj}
    (s : StrongSection E Y₂ D₂ π₂ (jointRequests.map coreCut)) (c : completeInside E Y₂ D₂)
    (w : readBench E D₂ E.omega E.empty (e.j i) (e.j A) (e.j C₀) (e.j R) (e.j Z) (e.j k)
      G₀ (e.j H)) :
    fulfilled V U C₀ R i I E Y₂ (localRead e G₀) ∧
      beacon V U A C₀ R Z i k I E Y₂ e (localRead e G₀) := by
  obtain ⟨⟨p,q,r⟩,⟨N,n,b,d⟩,t⟩ := w.recover v j.2.1 j.2.2.1 (h.restrictions i₀ l j)
  have u := h.transitive _ j.1
  refine ⟨⟨fun _ _ z => m.raiseValid a s c (p _ _ z),
    fun _ _ _ _ z x f => q _ _ _ _ z x (m.lowerCommon a s c f),?_⟩,
    ⟨_,u _ n,b,m.raiseCover a s c d⟩,t⟩
  intro D i₁ f
  obtain ⟨_,k₁,k₂,k₃⟩ := r _ (j.2.2.2 _ i₁ f.1) f
  exact ⟨_,u _ k₁,k₂,m.raiseDense a s c k₃⟩

end IU13B2.Dyadic.InternalTree.Loom
