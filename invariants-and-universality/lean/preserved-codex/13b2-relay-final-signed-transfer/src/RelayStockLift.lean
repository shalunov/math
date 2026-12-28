import RelayStockEvery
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
variable {σ : Fin 24 → V.obj} {r : GraphReader V}

theorem Serviced.deck_lift [Countable V.obj]
    (h : Serviced V U J B R)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c₀)))
    (j : V.mem J V.omegaTwo) (o : V.mem V.empty J)
    (a : agreesOn V fullQueries S U N.carrier N.edges B R (refArgs V r π z) (readWindow σ))
    (m : ∀ x ∈ stored V r, V.mem x S) (fix : Fixtures V P L r.tags r.observer)
    (n : finiteProbe V (decidingLaws (testedLaws l)) z x y β U Y B R F (readWindow σ))
    (c : Count V Y) (i : V.mem q F) (k : σ 4 = π) (g : Grid V π)
    (w : quickRead V B (readerOf V (readWindow σ) 8).observer J)
    (r' : quickRead V Q r.observer J)
    (d : deckVotes V U J B R π (σ 21) (σ 22)) :
    consistentInputs sys c₀ N r (readerOf V (readWindow σ) 8) U B R q := by
  have z₀ : V.mem (σ 4) U := n.enters 4
  rw [k] at z₀
  have l₀ : ∀ θ ∈ serviceLaws, Sat V U (requestSlots V B R (readWindow σ)) θ :=
    fun _ e => n.axioms _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ e))))
  have fr := (basicLaws.section _ n.pair.ground n.omega z₀ g l₀).1
  have t := (a.reduce (l := machineQueries) (fun _ u => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ u)))).registers m
  have b : σ 22 = r.tags := t.tags
  have u := ZFCModel.trans (sub_bound n.pair.sub) c
  have e := h.every_step u fr d z₀ (n.enters 21) (n.enters 22) g j sys c₀
    (b.symm ▸ fix) w r'
  exact h.candidate_lift u sys c₀ N j o e w (n.pair.generic.inside _ i).2

end IU13B2.Dyadic.InternalTree.Loom
