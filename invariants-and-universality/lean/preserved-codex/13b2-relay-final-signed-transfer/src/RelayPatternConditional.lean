import RelayPatternNested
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

def regularTest (M : Presentation O) (r : GraphReader V) (π z a b c d x y : V.obj) (β : Prop) :=
  (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧
      ((pairReal V π c x y ∧ (pairReal V π d x y ↔ β)) ∨
        (¬pairReal V π c x y ∧ codedPossible M r π z x y β)))

def calibrated (M : Presentation O) (r : GraphReader V) (A π z a b c d : V.obj) :=
  Grid V π ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧ V.mem c (C V) ∧ V.mem d (C V) ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
      (V.atPair A x y ↔ β) ↔ regularTest M r π z a b c d x y β

theorem numericReader.upgrade [Countable V.obj] {r r' : GraphReader V}
    (k : numericReader M r A) (a : readsGraph M r Q₀ R₀ p q τ)
    (a' : readsGraph M r' Q₀ R₀ q q₀ τ) (v : vertical V A)
    (t : Count V B) (z₀ : ∀ x y, V.mem x (C V) → ¬ V.mem x B → V.mem y (C V) →
      ∃ t, Refines O t q₀ ∧ ∀ {G : Set V.obj}, Generic O G → t ∈ G → rootValue V Q₀ R₀ G x y) :
    ∃ π z a b c d, calibrated M r' A π z a b c d := by
  obtain ⟨π,z,i,b,g,m,u,w,y⟩ := k
  obtain ⟨c,f,e⟩ := code_exception g t
  obtain ⟨d,h,n⟩ := repair_code g v t
  refine ⟨π,z,i,b,c,d,g,m,u,w,f,h,?_⟩
  intro x y' s r₀ β
  unfold regularTest
  rw [e x y' s r₀,n x y' s r₀]
  by_cases j : pairReal V π i x y'
  · simpa only [j,true_and,not_true_eq_false,false_and,or_false] using
      (y _ _ s r₀ β).2.1 j
  have p (β) := (y _ _ s r₀ β).1
  unfold markedPossible at p
  simp only [j,false_and,not_false_eq_true,true_and,false_or] at p ⊢
  by_cases l : V.mem x B
  · simp [l]
  simp only [l,false_and,not_false_eq_true,true_and,false_or]
  exact a.nested a' s r₀ p (z₀ _ _ s l r₀) β

end IU13B2.Dyadic.InternalTree.Loom
