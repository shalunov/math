import WeftEvaluatorCode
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

def codedRun (M : Presentation O) (g : Generic O G) (a : GraphReader V)
    (π z x y : V.obj) (β : Prop) :=
  let e := checkInclusion M g
  let E := extension M g
  ∃ H b v t, runs a e H b v ∧ inputTape M g a t ∧ E.mem t H ∧
    Pass E E.omega (C E) (e.j a.tags) E.empty E.empty (e.j x) (e.j y) (E.app v t) ∧
    (pairReal E (e.j π) (e.j z) (e.j x) (E.app b t) ↔ β)

def codedPossible (M : Presentation O) (r : GraphReader V) (π z x y : V.obj) (β : Prop) :=
  ∃ q, O.valid q ∧ ∀ {G : Set V.obj}, ∀ g : Generic O G,
    q ∈ G → codedRun M g r π z x y β

def markedPossible (M : Presentation O) (r : GraphReader V) (π z a b x y : V.obj) (β : Prop) :=
  (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧ codedPossible M r π z x y β)

theorem marked_eq (v : evaluatorCode V π X Y K i z)
    (M : Presentation O) (r : GraphReader V) (a b x y : V.obj) (β : Prop) :
    markedPossible M r π z a b x y β ↔ totalPossibility M r X Y K π i a b x y β := by
  have y₀ {G : Set V.obj} (g : Generic O G) :
      codedRun M g r π z x y β ↔ pairedPositive M g r X Y K π i x y β := by
    unfold codedRun pairedPositive pairedPoint
    simp only [v.2]
  refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => and_congr_right fun _ => ?_))
  exact ⟨fun h {_} g p => (y₀ g).mp (h g p),fun h {_} g p => (y₀ g).mpr (h g p)⟩

end IU13B2.Dyadic.InternalTree.Loom
