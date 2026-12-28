import RelayBindBase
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


def jointDigits (V : ZFCModel.{0}) (P L J U B R Z S p q K : V.obj) :=
  V.mem q P ∧ boundedRows V B P K ∧ necessary V P L q (fun G =>
    LocalFilter V B R U (projectedHit V K G) ∧ p ∈ projectedHit V K G ∧
      ∀ a n, V.mem n V.omega → V.mem a J →
        (observedBits V Z (projectedHit V K G) a n ↔ observedBits V S G a n))

theorem Serviced.master [Countable V.obj] (h : Serviced V U J B R) (n : Count V U)
    (it : Iteration V P L T D₀) (c : Cut V P J P) (j₀ : V.mem J V.omegaTwo)
    (e : eachStep V P L U B R Z S J) (m : V.mem V.empty J)
    (r : quickRead V B Z J) (v : V.mem p B) :
    ∃ q K, jointDigits V P L J U B R Z S p q K := by
  obtain ⟨A,d⟩ := cut_exists V B V.empty
  obtain ⟨X,k⟩ := cut_exists V P V.empty
  obtain ⟨q,K,l,w,_⟩ := h.through_all n it j₀ e m A X B P d k h.cut_whole c _ _ _
    (h.zero it d k v Z S)
  refine ⟨q,K,w.1,w.2.1,?_⟩
  intro o G g i
  obtain ⟨⟨f,_,t⟩,y⟩ := w.2.2.2 o G g i
  have z := g.weaker _ i _ ⟨w.1,blank it,(it.projections.restrict _ (V.laws.omegaTwo_spec.1.1.1 _ j₀ _ m)
    _ _ w.1 l).2.1⟩
  refine ⟨f,t p ((one_hit p z p).mpr rfl) _ (h.project _ v).1,r.join h j₀ f ?_⟩
  intro a a₀
  obtain ⟨C,u⟩ := cut_exists V B (V.succ a)
  exact ⟨C,u,y a a₀ _ rfl C u⟩

end IU13B2.Dyadic.InternalTree.Loom
