import RelayHonestDecision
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

def soundPanel (sys : System V P L T D₀ φ ψ) (c₀ : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))) (r : GraphReader V)
    (l forms : List Formula) (S π z x y : V.obj) (β : Prop) :=
  ∃ U Y B R F q, ∃ σ : Fin 24 → V.obj,
    Count V Y ∧ finiteProbe V (decidingLaws l) z x y β U Y B R F (readWindow σ) ∧
    σ 4 = π ∧ V.mem q F ∧ everyReading V U B R q V.omega σ (certifiedProbe (registered V π z) β) ∧
    V.sub S U ∧ agreesOn V forms S U M.carrier M.edges B R (refArgs V r π z) (readWindow σ) ∧
    ∀ p, V.mem p B → consistentInputs sys c₀ M r (readerOf V (readWindow σ) 8) U B R p

theorem sound_sample (sys : System V P L T D₀ φ ψ) (c₀ : Cut V P J Q)
    (j₀ : V.mem J V.omegaTwo) (M : Presentation (internalOrder (cut_order sys.iter.orderOn c₀))) (r : GraphReader V)
    (w : alphabet V J S) (g : Grid V π) (m : V.mem z (C V))
    (v : V.mem x (C V)) (u : V.mem y (C V))
    (a : readsGraph M r Q₀ R₀ p q τ) (β : Prop)
    (k : codedPossible M r π z x y β)
    (h : readSide M (probes V r π z x y) (decidingLaws l)) (forms : List Formula)
    [Countable V.obj] :
    soundPanel sys c₀ M r l forms S π z x y β := by
  let s := probes V r π z x y
  let φ := certifiedProbe (registered V π z) β
  have t : canEvaluate M φ s := by
    obtain ⟨j,e,b⟩ := k
    exact ⟨j,e,fun {_} i y₀ => (evaluated_cert M i r (a.2.2 i).1 g _ _ _ _).mp (b i y₀)⟩
  obtain ⟨X,A,U,f,B,Y,G,q',e,supp,route,c,d,b,o,q₀,i,_⟩ :=
    sample_at_decision sys c₀ j₀ M (graph_slots _ _ _ _ _) t (decidingLaws l ++ ((ciFeed 0 1 2 3 4).choose :: forms)) w.small
  have f₀ := e.hull.c
  have hw := (f₀.maps.1.2 _ f₀.hull.nat).1
  rw [f₀.omega] at hw
  let σ : Fin 24 → V.obj := fun n => s n.val
  have eq : readWindow (V.app f ∘ σ) = V.app f ∘ s :=
    (window_map (V.app f) σ).trans (congrArg (fun u => V.app f ∘ u) (window_arguments r π z x y))
  refine ⟨U,Y,V.app f M.carrier,V.app f M.edges,B,q',V.app f ∘ σ,e.small,?_,
    f₀.grid g (d 4),q₀,fixedDecision.readings ?_,e.hull.covers w.transitive c,?_,?_⟩
  · rw [eq]
    refine ⟨b,hw,fun n => (f₀.maps.1.2 _ (d n)).1,f₀.real m (d 5),f₀.real v (d 6),
      f₀.real u (d 7),?_,(inside_both _ _ _ _ _).mp i |>.1⟩
    intro θ z'
    have h₁ := (e.hull.sat (r₀ := requestSlots V M.carrier M.edges s)
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ z'))))
      (in_push _ (in_push _ d e.elect.hasL) e.elect.hasP)).mpr (h θ z')
    unfold requestSlots at h₁ ⊢
    change Sat V U (V.app f ∘ push M.carrier (push M.edges s)) θ at h₁
    rw [compose_pair] at h₁
    exact h₁
  · rw [eq]; exact o
  case refine_4 =>
    refine e.hull.for_all (sys := sys) (c₀ := c₀) (N' := M) List.mem_cons_self ?_
      (d 21) rfl c w supp e.elect.hasP e.elect.hasL route
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ List.mem_cons_self)))
  rw [eq]
  have k' := e.hull.resolves e.elect.hasP e.elect.hasL d w.transitive c (l := forms)
    (fun _ n => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ n)))))
  intro u m θ n
  unfold refArgs
  rw [probe_clear,←probe_clear r π z x y]
  exact k' _ m _ n

end IU13B2.Dyadic.InternalTree.Loom
