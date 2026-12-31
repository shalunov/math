import MartinLR.Transfer.TrialBet
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}
variable {R₄ R₅ : Γ → Real M}
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
open IU8114.Finite
variable {F : Real M} {name : N M}
variable (allowed : E U)
variable (written : Implements (join d₁ U) e₁ (report J (J.observer B v v' y')))
variable (actual : Joint.graph L C.K U R T) (rand : MartinLof Z R)
variable (access : Computes C.o (Joint.sign L U))
variable (right : ∀ m, n≤m → Agree (guess L F p m (Cyl U (L.pos m))) D (L.len m))


def timesAt (q l z i : N M) := L.pos (pos J q l z i)

theorem timesIn (q l z : N M) : Inside (timesAt J L q l z) :=
  graph_exists ((FnV.fixed L.posPC.1).call ((FnV.fixed
    (posPC J (kon q) (kon l) (kon z) ident).1).call (Num.norm (IU823FO.V.root M))))

theorem timesInc (q l z i : N M) : timesAt J L q l z i<timesAt J L q l z (S i) :=
  L.posInc _ _ (strictR _ (IU823FO.next i))

include eq key allowed written actual rand access right

theorem winner (h : n≤k) (g : Counted J (J.observer B v v' y') D T k c x t j l z
    (assigned J L U (lo x) l z)) :
    let f := bid L C.K R F p (named J (lo x) j)
    Prediction.Win (Signs.watch Signs.wager f) (Signs.watch Signs.predict f)
      (Prediction.quota (plan c (lo x)).s) U := by
  intro f
  let O := J.observer B v v' y'
  let q := lo x
  let s := timesAt J L q l z
  obtain ⟨w,r,_,d,y,a⟩ := g
  have b {i} := trial_bet (i:=i) J v v' y' eq key L allowed written actual rand access right h w
  have z₀ := Book.ticket J O w.1
  have e := lanes J z₀.visit
  have j' : Inside f := bidIn L key _ _ _ _
  have t : Inside s := timesIn J L _ _ _
  apply Signs.win (n:=lanesAt J q) j' t (fun i _ => timesInc J L _ _ _ i)
  · intro i l
    obtain ⟨u,v,a,_⟩ := b l
    exact ⟨u,v,a⟩
  · exact fun _ _ b => outside J v v' y' eq key L allowed written actual rand
      (Slots.entry J O z₀) F p b
  rw [←e] at y a
  apply ll y
  apply (tally_card d _).subset (tally_card (Signs.paidD j' t U) _)
  intro i h
  exact ⟨(b h.2).2.2.2 (a i h.2 h.1),h.2⟩

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
