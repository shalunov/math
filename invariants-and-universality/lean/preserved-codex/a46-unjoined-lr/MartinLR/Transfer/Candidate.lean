import MartinLR.Transfer.SlotRange
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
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

def nextAt (k c q l z s i u : N M) (T : Real M) :=
  Signs.nextWord (L J O k c q l z) (names J O k c q l z T)
    (Chunks.valid J O k c q l z T) (Chunks.rows c q) s i u

def testAt (a : Fn M) (k c q l z s i w : N M) (T : Real M) :=
  passes J O a (sample (pred w)) T k c q (chunk c q l)
    (position c q z (S (Spacing.endAt s i)))

def output (a : Fn M) (k c q l z s i u : N M) (T : Real M) :=
  let w := nextAt J O k c q l z s i u T
  if testAt J O a k c q l z s i w T then w else 0

theorem propD (k c q l z : N M) (v : RV A R') (i : Num A I) (w : Num A H) :
    IU823FO.D A (fun r => P J O k c q l z (R' r) (I r) (H r)) :=
  Chunks.listedD J O k c q _ (serialD _ _ i) w v

theorem rankD' (k c q l z : N M) (v : RV A R') (i : Num A I) (s : Num A U') (w : Num A H) :
    IU823FO.D A (fun r => Words.AtRank (P J O k c q l z (R' r)) (I r) (U' r) (H r)) :=
  (propD J O k c q l z v i w).and ((tallyD (P:=fun r => P J O k c q l z (R' r) (I r))
    (propD J O k c q l z v.up i.up (Num.norm (V.last _))) w).eq s)

theorem nameD (k c q l z : N M) (v : RV A R') (i : Num A I) (s : Num A U') :
    RV A (fun r => names J O k c q l z (R' r) (I r) (U' r)) :=
  sampleD (minD (P:=fun r => Words.AtRank (P J O k c q l z (R' r)) (I r) (U' r))
    (rankD' J O k c q l z v.up i.up s.up (Num.norm (V.last _))))

theorem presentD (k c q l z : N M) (v : RV A R') (i : Num A I) (s : Num A U') :
    IU823FO.D A (fun r => Chunks.valid J O k c q l z (R' r) (I r) (U' r)) := by
  let j := Num.norm (V.last A)
  apply IU823FO.D.and
  · apply IU823FO.D.exN
    exact rankD' J O k c q l z v.up i.up s.up j
  apply IU823FO.D.allN
  exact (j.le i.up).imp (propD J O k c q l z v.up j
    (cylD (nameD J O k c q l z v.up i.up s.up) ((FnV.fixed (length_in J O k c q _ _ z)).call j)))

def available (k c q l z s i u : N M) (T : Real M) :=
  pending (L J O k c q l z) (names J O k c q l z T)
    (Chunks.valid J O k c q l z T) (Chunks.rows c q)
    (Spacing.endAt s (S i)) (midAt s i) u

theorem availD (k c q l z s i : N M) (u : Num A U') (v : RV A R') (w : Num A I) :
    IU823FO.D A (fun r => available J O k c q l z s i (U' r) (R' r) (I r)) :=
  (w.lt (Num.const _)).and ((presentD J O k c q l z v (Num.const _) w).and
    ((cylD (nameD J O k c q l z v (Num.const _) w) (Num.const _)).s.eq u))

theorem nextD (k c q l z s i : N M) (u : Num A U') (v : RV A R') :
    Num A (fun r => nextAt J O k c q l z s i (U' r) (R' r)) := by
  let j := Num.norm (V.last A)
  let p := availD J O k c q l z s i u.up v.up j
  let m := minD (P:=fun r => available J O k c q l z s i (U' r) (R' r)) p
  let t := L J O k c q l z (midAt s (S i))
  let a := Spacing.endAt s (S i)
  let w := (cylD (nameD J O k c q l z v (Num.const a) m) (Num.const t)).s
  let b := (cylD (nameD J O k c q l z v.up (Num.const a) j) (Num.const t)).s
  apply Num.cond _ w (Num.const _)
  exact (IU823FO.D.exN p).and (IU823FO.D.allN (p.imp (b.eq w.up)))

theorem testD (h : Inside a) (k c q l z s i : N M) (w : Num A U') (v : RV A R') :
    IU823FO.D A (fun r => testAt J O a k c q l z s i (U' r) (R' r)) := by
  apply (Num.const _).lt
  apply timesD (Num.const _)
  exact Grid.blockD (F:=fun r => erased J O a (sample (pred (U' r))) (R' r) k c q)
    (erasedVar J O h k c q (sampleD w.pred.up) v.up (Num.norm (V.last A))) (Num.const _) (Num.const _)

theorem outputD (h : Inside a) (k c q l z s i : N M) (u : Num A U') (v : RV A R') :
    Num A (fun r => output J O a k c q l z s i (U' r) (R' r)) :=
  let w := nextD J O k c q l z s i u v
  Num.cond (testD J O h k c q l z s i w v) w (Num.const _)

end Book
end Visits
end MartinLR.Transfer

