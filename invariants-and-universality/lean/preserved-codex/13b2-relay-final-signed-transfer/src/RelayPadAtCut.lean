import RelayPadPlayback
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

def consistentInputs (sys : System V P L T D₀ φ ψ) (c₀ : Cut V P J Q)
    (N' : Presentation (internalOrder (cut_order sys.iter.orderOn c₀)))
    (r t : GraphReader V) (U B R q₀ : V.obj) :=
  ∃ G, ∃ g₀ : Generic (internalOrder (cut_order sys.iter.orderOn c₀)) G,
    let e := checkInclusion N' g₀
    let E := extension N' g₀
    ∃ F, LocalFilter E (e.j B) (e.j R) (e.j U) (SetOf E F) ∧ E.mem (e.j q₀) F ∧
      sameInputs N' g₀ J r t F

theorem one_run_possible (g₀ : Generic O G) (m : readsGraph M r Q₀ R₀ p q τ)
    (i : codedRun M g₀ r π z x y β) :
    codedPossible M r π z x y β := by
  have j := (evaluated_probe M g₀ r (m.2.2 g₀).1 π z x y β).mp i
  have f := graph_slots r π z x y
  obtain ⟨s,w,_⟩ := f.names M
  obtain ⟨N,k⟩ := generic_label V M.carrier
  obtain ⟨a,d⟩ := labels_total V M.carrier V.omega
  obtain ⟨h,h₀,t⟩ := (evaluated_iff M g₀ _ w k d).mp j
  exact ⟨h,g₀.valid _ h₀,fun {_} g i' =>
    (evaluated_probe M g r (m.2.2 g).1 _ _ _ _ _).mpr
      ((evaluated_iff M g _ w k d).mpr ⟨_,i',t⟩)⟩

theorem aligned_vote [Countable V.obj]
    (u : exposedTape sys c₀ N' r) (d : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (h : alphabet V J S) (m : ∀ x ∈ stored V r, V.mem x S)
    (g : Grid V π) (n : Count V Y)
    (b : finiteProbe V (decidingLaws l) z x y β U Y B R F (readWindow σ))
    (k : σ 4 = π) (i : V.mem q₀ F)
    (o : everyReading V U B R q₀ V.omega σ (certifiedProbe (registered V π z) β))
    (l₀ : V.sub S U)
    (a : agreesOn V fullQueries S U N'.carrier N'.edges B R (refArgs V r π z) (readWindow σ))
    (w : consistentInputs sys c₀ N' r (readerOf V (readWindow σ) 8) U B R q₀) :
    codedPossible N' r π z x y β := by
  obtain ⟨_,g₀,F₀,p₀,z₀,t₀⟩ := w
  have y₀ := a.reduce (l := machineQueries) (by intro θ n'; simp [fullQueries,signalQueries,n'])
  have x₀ := acceptedAll.verify (openPanel.accept b n i o) b k y₀ h g N' g₀ F₀ p₀ z₀
  have t' := a.exposed (c₀ := c₀) u d v j h m b.pair.ground b.pair.carrier b.pair.order b.enters l₀
  exact one_run_possible g₀ v (t'.actual (c₀ := c₀) u d v j g₀ _ p₀ t₀ x₀)

end IU13B2.Dyadic.InternalTree.Loom
