import RelayShelfSequence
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

theorem closed_tests (a : testsAt M r π z l) : testsAt M r π z (sliceLaws ++ l) := by
  intro x y i j θ k
  rcases List.mem_append.mp k with b|b
  · exact basicLaws.true_in _ _ _ _ b
  exact a x y i j θ b

theorem robust_needed [Countable V.obj] {a : Plate V}
    (h : signedPanel V forms π S M.carrier M.edges (refArgs V r π z) a)
    (w : alphabet V J S) (g : Grid V π) (m : V.mem z (C V))
    (v : V.mem x (C V)) (u : V.mem y (C V))
    (d : readsGraph M r Q₀ R₀ p q τ) (b : testsAt M r π z l) (k : codedPossible M r π z x y β) :
    robustDigits V (certifiedProbe (registered V π z) β) (sliceLaws ++ l) forms a π z x y β :=
  (robust_sample M r w g m v u d β k (decidingLaws.at_reader (closed_tests b) _ _ v u) forms).encode
    h w.transitive g m v u

def obstructionAt (sys : System V P L T D₀ φ ψ) (c₀ : Cut V P J Q)
    (N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀)))
    (r : GraphReader V) (S π z x y : V.obj) (β : Prop) (l : List Formula) :=
  ∃ U Y B R F q, ∃ σ : Fin 24 → V.obj,
    Count V U ∧ Count V Y ∧
    finiteProbe V (decidingLaws (sliceLaws ++ l)) z x y β U Y B R F (readWindow σ) ∧
    σ 4 = π ∧ V.mem π U ∧ V.mem q F ∧
    everyReading V U B R q V.omega σ (certifiedProbe (registered V π z) β) ∧
    V.sub S U ∧ agreesOn V fullQueries S U N'.carrier N'.edges B R (refArgs V r π z) (readWindow σ) ∧
    certifiedSlices V U B R J ∧
    ¬ consistentInputs sys c₀ N' r (readerOf V (readWindow σ) 8) U B R q

theorem no_lift [Countable V.obj] {a : Plate V}
    (h : signedPanel V fullQueries π S N'.carrier N'.edges (refArgs V r π z) a)
    (u : exposedTape sys c₀ N' r) (d : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (w : alphabet V J S) (m : ∀ x ∈ stored V r, V.mem x S)
    (g : Grid V π) (n : V.mem z (C V)) (i : V.mem x (C V)) (k : V.mem y (C V))
    (b : robustDigits V (certifiedProbe (registered V π z) β) (sliceLaws ++ l) fullQueries a π z x y β)
    (o : ¬ codedPossible N' r π z x y β) :
    obstructionAt sys c₀ N' r S π z x y β l := by
  obtain ⟨U,Y,B,R,F,q',s,t₀,b₀,k₀,i₀,o₀,l₀,a₀,c⟩ := b.slices h w g n i k
  have a' : V.mem (s 4) U := b₀.enters 4
  rw [k₀] at a'
  exact ⟨U,Y,B,R,F,q',s,ZFCModel.trans (sub_bound b₀.pair.sub) t₀,t₀,b₀,k₀,a',i₀,o₀,l₀,a₀,c,
    fun y₀ => o (aligned_vote u d v j w m g t₀ b₀ k₀ i₀ o₀ l₀ a₀ y₀)⟩

end IU13B2.Dyadic.InternalTree.Loom
