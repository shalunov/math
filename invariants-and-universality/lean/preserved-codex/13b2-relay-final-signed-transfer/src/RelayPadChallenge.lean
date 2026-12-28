import RelayPadTransport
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

variable {r : GraphReader V} {σ : Fin 24 → V.obj}

theorem acceptedAll.verify
    (a : acceptedAll V (certifiedProbe (registered V π z) β) U Q R q V.omega σ)
    (h : finiteProbe V l z x y β U Y Q R B (readWindow σ)) (w : σ 4 = π)
    (d : agreesOn V machineQueries S U P L Q R (refArgs V r π z) (readWindow σ))
    (t : alphabet V J S) (g : Grid V π)
    (M : Presentation O) (g₀ : Generic O G) :
    let e := checkInclusion M g₀
    let E := extension M g₀
    ∀ F, LocalFilter E (e.j Q) (e.j R) (e.j U) (SetOf E F) → E.mem (e.j q) F →
      instantRead E (moveReader e (readerOf V (readWindow σ) 8)) (e.j (readWindow σ 3))
        F (e.j π) (e.j z) (e.j x) (e.j y) β := by
  intro e E F i k
  obtain ⟨X,p,v⟩ := a M g₀ F i k
  rw [window_map] at v
  have b := ((inside_both _ _ _ _ _).mp v).2
  have y₀ (n) := p.sub _ ((e.mem _ _).mpr (h.enters n))
  have m := (cert_formula _ _).choose_spec.2 E _ p.extension _
    (in_push _ (in_push _ y₀ (p.sub _ ((e.mem _ _).mpr h.omega))) p.filter) b
  change certifiedRead E (e.j V.omega) (e.j (readWindow σ 0)) (e.j (readWindow σ 1))
    (e.j (readWindow σ 2)) (moveReader e (readerOf V (readWindow σ) 8))
    (e.j (readWindow σ 3)) F (e.j (σ 4)) (e.j (readWindow σ 5)) (e.j (readWindow σ 6))
    (e.j (readWindow σ 7)) (registered V π z) β at m
  obtain ⟨s₀,s₁,s₂⟩ := d.small t.omega t.transitive
  have l₀ : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  have l₁ : e.j V.two = E.two := (e.succ _).trans (congrArg E.succ l₀)
  rw [s₀,s₁,s₂,e.zero,l₀,l₁,e.natural,w,h.zed,h.input,h.output,registered_move e g] at m
  exact (certified_iff (grid_up g e) _).mp m

theorem openPanel.accept {θ : Formula}
    (h : finiteProbe V (decidingLaws l) z x y β U Y Q R B (readWindow σ)) (n : Count V Y)
    (k : V.mem q B) (o : everyReading V U Q R q V.omega σ θ) :
    acceptedAll V θ U Q R q V.omega σ := by
  refine o.accepted h.pair (ZFCModel.trans (sub_bound h.pair.sub) n) k h.omega ?_
    (r₀ := requestSlots V Q R (readWindow σ))
    (fun _ e => h.axioms _ (List.mem_append_left _ e)) h.pair.carrier
  intro i
  simpa only [readWindow,dite_eq_left i.isLt] using h.enters i.val

end IU13B2.Dyadic.InternalTree.Loom
