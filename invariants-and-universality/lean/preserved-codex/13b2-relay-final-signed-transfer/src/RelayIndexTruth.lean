import RelayIndexLift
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

variable {sys : System V P L T D₀ φ ψ} {c₀ : Cut V P J Q}
variable {N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))}
variable {r : GraphReader V} {a : Plate V}

theorem mounted_iff [Countable V.obj]
    (u : exposedTape sys c₀ N' r) (d : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (o : V.mem V.empty J) (w : alphabet V J S)
    (m : ∀ x ∈ stored V r, V.mem x S) (g : Grid V π)
    (fix : Fixtures V P L r.tags r.observer) (early : quickRead V Q r.observer J)
    (h : signedPanel V pulseQueries π S N'.carrier N'.edges (refArgs V r π z) a)
    (pt : pointsTo V π S J a n) (t : testsAt N' r π z l)
    (b : V.mem z (C V)) (i : V.mem x (C V)) (k : V.mem y (C V)) :
    codedPossible N' r π z x y β ↔
      mountedDigits V (certifiedProbe (registered V π z) β) (testedLaws l)
        pulseQueries a n π z x y β := by
  constructor
  · intro e
    have sample := mounted_sample sys c₀ j N' r fix w g b i k v β e
      (decidingLaws.at_reader (closed_tests t.service) x y i k)
    exact mountedPanel.encode h w pt sample g b i k
  intro e
  exact (e.decode h w pt g b i k).possible (c₀ := c₀) u d v j o w m g fix early

end IU13B2.Dyadic.InternalTree.Loom
