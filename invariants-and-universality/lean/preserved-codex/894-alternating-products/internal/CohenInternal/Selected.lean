import CohenInternal.Skip
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

variable {g : Grid n w} {s₀ z l₀ : N M}

variable {v : N M}

theorem selected_failures (ad : AD M) (den : Density M) {r d : Op M}
    (l : ReverseTable (indexed (hi (hi (hi e)))) p)
    (f : MixForward A n e p r)
    (a : InCyl G (look w n))
    (b : Relative99 (MixEscape A n e r d j T G) (look w (S n)))
    (o : Output (lo e) (join (bank A T n n) G) Z)
    (v : h = mixRate n j w) :
    ∃ k₀, ∀ k, k₀ ≤ k → Rare ((mixSeries h).tickets k) (requestError n h)
      (fun i => (canon (slots k) (pow h)).get i (Cyl Z k) = 0 ∧
        MixTicketMiss r (bank A T n n) n w ((mixSeries h).args j w k i)) := by
  let v₀ := indexed (hi (hi (hi e)))
  let B := bank A T n n
  let X := join B G
  let m := S (S (S (lo (look w (S n)))))
  obtain ⟨k₀,s⟩ := uniform_decay ad den v₀ A X Z (lo (hi e)) (reserve j w) m
  refine ⟨k₀,fun k y => ?_⟩
  obtain ⟨q,z⟩ := skip_program r (Cyl Z k)
  have t := (mixSeries h).args_in j w k
  have g : Rare ((mixSeries h).tickets k) (requestError n h)
      (fun i => ¬Majority (look w (S n)) (fun R =>
        Hits q (graph (join X R)) ((mixSeries h).args j w k i))) := by
    apply fair_tickets t q X _ _ b s
    rintro R ⟨⟨Z',V,Y,c,_,x,u,_,e₀,w₀⟩,_⟩ a
    have r₀ : Fiber (indexed (lo e)) B Z G := o
    have h₀ := r₀.unique c
    subst Z'
    exact skip_bound z l f x u e₀ ((Safe.grow (not_not.mp a) y) V x w₀) v
  apply g.sub (fail_majorityD _ _ t _) _ (fun _ _ u => skip_not_selected z a u.1 u.2)
  exact fun i => (((canon _ _).getD i (Num.const _)).eq (Num.const _)).and
    (mix_ticket_pred _ _ _ _ t i)

end CohenWords.Internal
