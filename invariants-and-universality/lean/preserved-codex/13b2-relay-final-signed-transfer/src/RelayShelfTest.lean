import RelayShelfDiagnosis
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

variable {r t : GraphReader V} {σ : Fin 24 → V.obj}
variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}

def filteredTests (sys : System V P L T D₀ φ ψ) (c₀ : Cut V P J Q)
    (N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀)))
    (Q₀ R₀ A f τ p : V.obj) :=
  ∃ r q π z a b c d S α, hardware V J r ∧ exposedTape sys c₀ N' r ∧
    TraceCondition N' Q₀ R₀ A f τ p ∧ readsGraph N' r Q₀ R₀ p q τ ∧
    calibrated N' r A π z a b c d ∧ alphabet V J S ∧ (∀ x ∈ stored V r, V.mem x S) ∧
    signedPanel V fullQueries π S N'.carrier N'.edges (refArgs V r π z) α ∧
    ∀ l, testsAt N' r π z l →
      (∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
        (V.atPair A x y ↔ β) → digitSign V π z a b c d α l x y β) ∧
      (matchesSigns V A π z a b c d α l ∨
        ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ ¬ pairReal V π a x y ∧ ¬ pairReal V π c x y ∧
          ∃ β : Prop, ¬ (V.atPair A x y ↔ β) ∧ codedPossible N' r π z x y (¬ β) ∧
          obstructionAt sys c₀ N' r S π z x y β l)

theorem stage_tests [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (c : Cut V P J Q) (j : V.mem J V.omegaOne) (n₀ : V.mem V.empty J)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : TraceCondition M Q₀ R₀ A f τ p) (a : readsGraph M r Q₀ R₀ p q τ)
    (v : vertical V A) (k : groundReader M r A) : filteredTests sys c M Q₀ R₀ A f τ q := by
  obtain ⟨r',q',π,z,a',b',c',d',S,d,e,t,u,w,o,i,j'⟩ :=
    panel_source sys c j n₀ s m M h a v (numeric_reader M a k)
  obtain ⟨α,l⟩ := j' fullQueries
  have j₀ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ j
  exact ⟨r',q',π,z,a',b',c',d',S,α,d,e,t,u,w,o,i,l,fun _ n =>
    w.diagnose l e d u j₀ o i n⟩

end IU13B2.Dyadic.InternalTree.Loom
