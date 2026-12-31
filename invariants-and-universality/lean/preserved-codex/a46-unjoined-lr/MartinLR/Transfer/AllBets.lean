import MartinLR.Transfer.IntervalBet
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


def allBids (K R F : Real M) (i : N M) :=
  let a := hi i
  let b := hi a
  let c := hi b
  let d := hi c
  bid L K R F (lo i) (cp (lo a) (cp (lo b) (cp (lo c) (lo d)))) (hi d)

def bets (K R F : Real M) (P : N M → Prop) := Signs.watch P (allBids L K R F)

theorem allIn (v : Computes o (IU823FO.bit K)) (R F : Real M) :
    Inside (allBids L K R F) :=
  let i := Num.norm (IU823FO.V.root M)
  graph_exists (bidD L v R F i.lo (i.hi.lo.cp (i.hi.hi.lo.cp (i.hi.hi.hi.lo.cp i.hi.hi.hi.hi.lo)))
    i.hi.hi.hi.hi.hi)

theorem flagsIn {P : N M → Prop} (p : LocalPred M P) (h : Inside f) : Inside (Signs.flag P f) :=
  graph_exists (Num.cond (p ((FnV.fixed h).call (Num.norm (IU823FO.V.root M)))) (Num.const _) (Num.const _))

theorem read_bets {P : N M → Prop} (r₀ : LocalPred M P) (v : Computes o (IU823FO.bit K))
    (R F : Real M) (p q r h j : N M) :
    lane j (lane h (lane r (lane q (lane p (bets L K R F P))))) =
      Signs.watch P (bid L K R F p (cp q (cp r (cp h j)))) := by
  apply Real.by_bit
  intro t
  simp only [lane_bit,bets,Signs.watch,(flagsIn r₀ (allIn L v R F)).bit_tape,
    (flagsIn r₀ (bidIn L v R F p (cp q (cp r (cp h j))))).bit_tape,
    Signs.flag,allBids,lo_cp,hi_cp]

theorem scale_eq (c q : N M) :
    Prediction.scale q (Walk.exponent c) (Walk.height c)=(plan c q).s :=
  Rates.scale_eq _ _ _

theorem draws_eq (s : N M) : Prediction.draws s=pow (4*s) := by
  rw [Rates.draws]
  simp only [Rates.samples,←Counting.mul_eq,Limit.mul_bridge]
  rfl

include eq key allowed written actual rand access right

theorem exceptional (ad : AD M) (y : MartinLof Y T)
    (t : Late J (J.observer B v v' y') D T) :
    Prediction.Exceptional (bets L C.K R F Signs.wager) (bets L C.K R F Signs.predict) U := by
  let O := J.observer B v v' y'
  have g : TLe C.K Y := by rw [y'] at key;exact key
  obtain ⟨b,l⟩ := late_count J v v' y' eq ad g y (packetPC J access) t
  refine ⟨p,?_⟩
  intro i
  let k := i+(b+n)
  obtain ⟨c,x,t₀,j,l,z,d⟩ := l k (ll (leP _ _) (leQ _ _))
  have a := Book.ticket J O d.1.1
  have u := (after_root J O a 0).1
  have e := node_id J a.visit
  refine ⟨lo x,llt (leP _ _) u,Walk.exponent c,Walk.height c,j,?_,?_⟩
  · rw [scale_eq,draws_eq]
    exact a.chosen.2.1
  rw [read_bets L Signs.wagerD key,read_bets L Signs.predictD key,scale_eq]
  have w := winner J v v' y' eq key L allowed written actual rand access right
    (ll (leQ _ _) (leQ _ _)) d
  simp only [named,e] at w
  exact w

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
