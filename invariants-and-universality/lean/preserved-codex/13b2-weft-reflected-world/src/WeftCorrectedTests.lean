import WeftRepairCode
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

def totalPossibility (M : Presentation O) (r : GraphReader V) (X Y K π i a b x y : V.obj) (β : Prop) :=
  (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧ jointPossible M r X Y K π i x y β)

def completeTests (M : Presentation O) (r : GraphReader V) (X Y K π i A : V.obj) :=
  ∃ a b, V.mem a (C V) ∧ V.mem b (C V) ∧ ∀ x y, V.mem x (C V) → V.mem y (C V) →
    (V.atPair A x y ↔ totalPossibility M r X Y K π i a b x y True) ∧
    (¬V.atPair A x y ↔ totalPossibility M r X Y K π i a b x y False)

theorem repair_tests (d : Grid V π) (v : vertical V A) {M : Presentation O} {r : GraphReader V}
    (h : JointTests M A B r X Y K π i) : completeTests M r X Y K π i A := by
  obtain ⟨a,l,q⟩ := code_exception d h.1
  obtain ⟨b,t,w⟩ := repair_code d v h.1
  refine ⟨a,b,l,t,?_⟩
  intro x y m n
  by_cases k : V.mem x B
  · simp only [totalPossibility,q _ _ m n,w _ _ m n,k,true_and,not_true_eq_false,
      false_and,or_false,iff_true,iff_false]
  simp only [totalPossibility,q _ _ m n,k,false_and,not_false_eq_true,true_and,false_or]
  exact h.2 x y m k n

end IU13B2.Dyadic.InternalTree.Loom
