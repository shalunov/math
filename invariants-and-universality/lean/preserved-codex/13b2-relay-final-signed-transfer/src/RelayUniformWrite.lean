import RelayUniformClause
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

theorem everyReading.digits {u : Fin 24 → V.obj} (b : Diagram V π Y d r)
    (a : downwardClosed V π r D) (k : inColumn V d Y U D)
    (w : everyReading V U (V.app d P) (V.app d L) (V.app d q) (V.app d i)
      (V.app d ∘ u) φ) : digitDecision V π r D P L q i u φ := by
  intro s T P' L' B c f q' i' v h p l j o m x
  obtain ⟨A,X,g,t,z,y⟩ := (h.force b.wellFounded a.1).read
  have e {a₀ b₀} (u₀ : linkedIndices V π D T f a₀ b₀) : V.app d a₀ = V.app g b₀ :=
    h.link.agree b t a h.column u₀.1 u₀.2.1 u₀.2.2
  have n := (V.laws.power_spec _ _).mp h.column.1
  have d₀ : V.app d ∘ u = V.app g ∘ v := funext fun i => e (m i)
  rw [t.accept h.filter (n _ o.2.1) (fun i => n _ (m i).2.1)]
  rw [h.link.ground b t a h.column k z,e p,e l,e j,e o,d₀] at w
  exact w X (V.app g B) (size_of_range t.list t.onto) y ( (t.bit _ _ (n _ j.2.1) h.filter).mp x)

end IU13B2.Dyadic.InternalTree.Loom
