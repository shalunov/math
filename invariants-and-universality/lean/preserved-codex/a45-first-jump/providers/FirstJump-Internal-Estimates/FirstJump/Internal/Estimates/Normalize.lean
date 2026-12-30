import FirstJump.Internal.Estimates.Average

/-! Restore the common dyadic denominators of a sampled table,
including any precision lost to prefix conditioning. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy

theorem normalize {m a n b r d l s j : N M}
    (h : stretch a (plus m l) ≤ times (stretch b r) n)
    (g : stretch n d ≤ stretch j (plus m s)) :
    stretch a d ≤ stretch (times b j) (plus r s) := by
  rw [stretch_assoc,times_comm] at h
  have q := stretch_mono d (ll (Dyad.stretch_ge _ l) h)
  rw [stretch_swap,←times_shift] at q
  have t := ll q (Grid.scaled_mono g _)
  rw [times_shift,times_comm,times_shift,stretch_assoc _ m s,stretch_swap _ m s] at t
  rw [stretch_assoc]
  exact cancel_stretch t

variable {R B U p d C : N M} {cr : Coins R} {cm : Coins B} {cu : Coins U}
  {T Z : Real M → Real M} {D : Real M → Prop} {v : Real M → N M}
  {q : Selector M} {a : Dyad M} {G : N M → N M → N M}

def denom (cr : Coins R) (cu : Coins U) (p : N M) :=
  plus cr.width (plus cu.width p)

def Budget (cm : Coins B) (cu : Coins U) (p d C : N M) (G : N M → N M → N M) :=
  stretch (norm₁ B U G) d ≤ stretch C (denom cm cu p)

theorem marginal_price (h : Decoder cr cm T D v) (law : Marginal T a)
    (l : q.l ≤ cr.width) (g : Matrix G) (e : Budget cm cu p d C G) :
    (⟨average cr cu D v q G,denom cr cu p⟩ : Dyad M) ≤
      ⟨stretch (times a.num C) q.k,d⟩ := by
  have t := marginal_average h law l cu g
  rw [times_shift,stretch_swap _ cr.width q.k,←times_shift,←times_shift] at t
  change stretch _ d ≤ stretch _ _
  rw [←times_shift]
  exact normalize t e

theorem joint_price (h : Decoder cr cm T D v) (law : Joint T Z a)
    (l : q.l ≤ cr.width) (matchZ : q.Matches Z) (g : Matrix G) (e : Budget cm cu p d C G) :
    (⟨average cr cu D v q G,denom cr cu p⟩ : Dyad M) ≤ ⟨times a.num C,d⟩ :=
  normalize (joint_average h law l matchZ cu g) e

end FirstJump.Internal.Estimates
