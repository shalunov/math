import RelayIndexSource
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

theorem mountedPanel.possible [Countable V.obj]
    (u : exposedTape sys c₀ N' r) (d : hardware V J r) (v : readsGraph N' r Q₀ R₀ p q τ)
    (j : V.mem J V.omegaTwo) (o : V.mem V.empty J) (w : alphabet V J S)
    (m : ∀ x ∈ stored V r, V.mem x S) (g : Grid V π)
    (fix : Fixtures V P L r.tags r.observer) (early : quickRead V Q r.observer J)
    (b : mountedPanel V (certifiedProbe (registered V π z) β) (testedLaws l)
      pulseQueries S J N'.carrier N'.edges (refArgs V r π z) π z x y β) :
    codedPossible N' r π z x y β := by
  obtain ⟨U,Y,B,R,F,q',s,c,n,k,i,h,p',a',f,vote⟩ := b
  have v₀ := a'.quick n.pair.ground n.pair.carrier n.pair.order n.enters p' w j
    (by rw [cut_carrier (sys := sys) (c₀ := c₀) N']; exact early)
  have a₀ := a'.reduce (l := seamQueries) (fun _ i => List.mem_cons_of_mem _ i)
  have full := a₀.reduce (l := fullQueries) (fun _ h' => List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')))
  have cut := n.slices k g (p' _ w.length) f
  have book := candidate_book (sys := sys) (c₀ := c₀) N' j o w n p' a₀ cut
  have z₀ : V.mem (s 4) U := n.enters 4
  rw [k] at z₀
  have l₀ : ∀ θ ∈ serviceLaws, Sat V U (requestSlots V B R (readWindow s)) θ :=
    fun _ e => n.axioms _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ e))))
  have l₁ := (basicLaws.section _ n.pair.ground n.omega z₀ g l₀).2
  have service : Serviced V U J B R :=
    ⟨⟨book,n.pair.ground,p' _ w.length,n.pair.carrier,n.pair.order,l₁ _ List.mem_cons_self,
      l₁ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,l₁ _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  exact aligned_vote u d v j w m g c n k i h p' full
    (service.deck_lift (sys := sys) (c₀ := c₀) N' j o full m fix n c i k g v₀ early vote)

end IU13B2.Dyadic.InternalTree.Loom
