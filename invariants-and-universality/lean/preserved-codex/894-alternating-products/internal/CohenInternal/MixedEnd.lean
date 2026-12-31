import CohenInternal.BinHorizon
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

theorem bin_beats (ad : AD M) (den : Density M) {r d : Op M}
    (l : ReverseTable (indexed (hi (hi (hi e)))) p)
    (f : MixForward A n e p r)
    (v : Typical (look w n) (fun g => Relative99 (MixEscape A n e r d j T g) (look w (S n)))) :
    Beats (mixSeries (mixRate n j w)) j w n (MixTicketMiss r (bank A T n n) n w) := by
  let h := mixRate n j w
  let N₀ := pow (requests (accuracy n) h)
  let B := bank A T n n
  obtain ⟨k₀,H,Z,g,t⟩ := mix_bins ad v N₀
  obtain ⟨k₁,y⟩ := common_late (m:=N₀) (rateAtD r B Z n j w h) (fun i a =>
    selected_failures ad den l f (g i a).1 (g i a).2.1 (g i a).2.2.1 rfl)
  refine ⟨plus k₀ k₁,fun k b => ?_⟩
  let tag := fun i => Cyl (atTime M Z i) k
  have u : Inside tag := graph_exists
    (cylD (Listing.Path.timeD (V.const Z) (Num.norm (V.root M))) (Num.const _))
  have inj : ∀ i j, i < N₀ → j < N₀ → tag i = tag j → i = j :=
    all_distinct tag _ fun i j a l e => t i j a l k (ll (leP _ _) b) e.symm
  exact paid_trials (g:=canon (slots k) (pow h)) u
    (mix_ticket_pred r B n w ((mixSeries h).args_in j w k))
    (fun i _ => slot_bound ⟨atTime M Z i,rfl⟩) inj (y k (ll (leQ _ _) b))

/-- Part 2 for every internal finite word, in its original order. -/
theorem mixed_word (ad : AD M) (den : Density M) (A W : Real M) (n : N M) :
    MixFull A W n := by
  apply byContradiction;intro f
  obtain ⟨e,p,r,d,j,w,h,l,u⟩ := mixed_adversary ad den f
  obtain ⟨T,v,z⟩ := u (mixSeries (mixRate n j w))
  exact z (bin_beats ad den h l v)

end CohenWords.Internal
