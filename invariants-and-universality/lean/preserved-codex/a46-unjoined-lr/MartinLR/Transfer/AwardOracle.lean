import MartinLR.Transfer.PaidOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 600000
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
variable {a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {K' L' R'' F' G' W' P' H' T'' S' U'' : Fn M}
variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

variable {T''' W'' : Fn M}

theorem deltaPC (c : Computes o a) (q : Computes o b) :
    Computes o (fun z => Rates.invDelta (plan (a z) (b z)).s) := by
  simp only [Rates.invDelta,←Counting.mul_eq,Limit.mul_bridge]
  exact powerPC (mulPC (kon 16) (Allocation.scalePC c q))

theorem sampleRankPC (c : Computes o a) (q : Computes o b) (p : Computes o P')
    (i : Computes o f) (v : Computes o g) :
    Computes o (fun z => sampleRank (a z) (b z) (P' z) (f z) (sample (g z))) :=
  let h := mulPC (kon 2) (Allocation.scalePC c q)
  Register.readPC (p.add (mulPC i h)) h v

variable {Sign : N M → Prop}

include y key in
theorem awardPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G')
    (s : Computes C.o S') (i : Computes C.o f)
    (v : Computes C.o g) (p : Computes C.o P') (r : Computes C.o U'')
    (m : Computes C.o W') (sign : Check C.o Sign) :
    Check C.o (fun j => Award J O (branch J (K' j) (a j) (b j) (T'' j))
      (K' j) (a j) (lo (b j)) (F' j) (G' j) (S' j) (P' j) (U'' j) (f j) (W' j) (Sign j) (sample (g j))) :=
  let u := trackPC J O y key k c x.left l z v s i r
  Test.orPC (eligiblePC J O y key k c x.left l z v s i r).neg
    ((Check.eq (sampleRankPC c x.left p i v) (minMatchPC J O y key k c x.left l z v s i r)).both
      (CDF.Kernel.Mesh.trialPC (sizePC J O y key k c x t l z s i)
        (spanPC J k (wPC O y)) (deltaPC c x.left) (functionPC J O y key k c x t l z s i v u)
        (choicePC J O y key k c x t l z s i v u) sign m (refinePC J O y key k c x t l z s i v m)))

theorem award_local (u : Inside a) (l₀ : span J O.width k≤h)
    (b₀ : cp (span J O.width k) (span J O.width k + m)≤h)
    (b₁ : cp 0 (digitAt c q p i + widthAt c q)≤h)
    (e : Agree T T' h) (l z s r : N M) (sign : Prop) :
    Award J O a k c q l z s p r i m sign T ↔ Award J O a k c q l z s p r i m sign T' :=
  award_eq J O (info_local J O u (e.mono l₀) c q l z s i)
    (Register.reading_local b₁ e) (Register.view_local C.order
      (sliceD J _ _ _ _ _ _ _ _) b₀ e) r sign

end Book
end Visits
end MartinLR.Transfer
