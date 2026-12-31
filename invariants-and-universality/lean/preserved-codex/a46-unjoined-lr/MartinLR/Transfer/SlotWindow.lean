import MartinLR.Transfer.EntryOracle

/-! The copied-row prefix budget fixes every preceding occupancy
decision as well as the current draw, spacing and sampled rank. -/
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

def same (m : N M) (T U : Real M) :=
  Agree (lane 0 T) (lane 0 U) (beginAt J O (S m))

include y'

theorem earlier_roll (h : same J O n T U) (v : i≤n) :
    roll J O T i=roll J O U i :=
  Allocation.read_roll J O (h.mono (ll (monoR _ (leP _ _)) (separated_full J O y' (ltS.mpr v))))

theorem persists (h : same J O n T U) (r : m≤n) (v : ActionAt J O T m q j l z i) :
    ActionAt J O U m q j l z i := by
  obtain ⟨e,d,p,g⟩ := (entry_iff J O).mp v.1
  have y := ll (le_of_lt (before_position J O v)) r
  refine ⟨(entry_iff J O).mpr ⟨e,?_,?_,g⟩,v.2⟩
  · intro a w u
    have b := Guard.future J e.2.1 a w
    unfold Guard.Future at b
    rw [(from_args J e.1).1] at b
    have t := (total _ _).resolve_left b
    apply d a w
    unfold Occupation
    rw [earlier_roll J O y' h (ll (le_of_lt t) y)]
    exact u
  rw [Picked,←earlier_roll J O y' h y]
  exact p

theorem same_draw (h : same J O n T U) (r : m≤n) (v : ActionAt J O T m q j l z i) :
    Allocation.phase J O T q j=Allocation.phase J O U q j ∧
    sampleRank (nodeID J q) q (rankStart J O q j) i T=
      sampleRank (nodeID J q) q (rankStart J O q j) i U := by
  let s := Allocation.scale J q
  let a := Allocation.start J O q j
  have y := ll (le_of_lt (before_position J O v)) r
  have g : j<blocks J q := ((entry_iff J O).mp v.1).2.2.1.2.1
  have t := h.mono (ll (Allocation.finished J O g) (separated_full J O y' (ltS.mpr y)))
  refine ⟨Allocation.pair_local (t.mono (monoR _ (leP _ _))),?_⟩
  unfold sampleRank Register.reading
  apply rank_agree
  intro e b
  rw [Binary.tail_bit,Binary.tail_bit]
  let d := Allocation.rankBits s
  let p := a+Allocation.pairBits s
  have l : p+i*d+e < p+Schedule.lanes s*d := by
    rw [show p+i*d+e=p+(i*d+e) by grind]
    exact strictR _ (index_lt v.2.1 b)
  apply t
  rw [Allocation.stride,show a+(Allocation.pairBits s+Schedule.lanes s*d)=p+Schedule.lanes s*d
    by unfold p;grind]
  exact l

theorem same_issue (h : same J O n T U) (r : m≤n)
    (v : ActionAt J O T m q j l z i) (u : N M) :
    issue J O T (root J q) (nodeID J q) (args J q) (stack J q) j l z i u=
    issue J O U (root J q) (nodeID J q) (args J q) (stack J q) j l z i u := by
  obtain ⟨a,b⟩ := same_draw J O y' h r v
  rw [issue,issue,(from_args J v.1.1).1,a,b]

end Slots
end Book
end Visits
end MartinLR.Transfer
