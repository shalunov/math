import MartinLR.Transfer.RuleCode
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

include key in
theorem priorPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G')
    (s : Computes C.o S') (i : Computes C.o f) :
    Property C.o (fun r => priorArea J (branch J (K' r) (a r) (b r) (T'' r))
      (K' r) (a r) (lo (b r)) (F' r) (G' r) (S' r) (f r)) := by
  let m := chunkPC c x.left l
  let h := fanPC c x.left
  let n := mulPC (serialPC h z (endPC s i).succ) m
  let e := mulPC (serialPC h z (endPC s i.succ)).succ m
  let u := (C.run.disp.ap (keyPC c (branchPC J k c x t n))).prev.right.succ
  exact (usedPC J (k.ap ident.left) (c.ap ident.left) (x.left.ap ident.left)
    (e.ap ident.left) ident.right).both (belowPC key (u.ap ident.left) ident.right)

theorem pastD (k c x t l z s i : N M) :
    LocalPred M (priorArea J (branch J k c x t) k c (lo x) l z s i) :=
  fun r => ((usedPC J (kon k) (kon c) (kon (lo x)) (kon (endTrial c (lo x) l z s i)) ident).localPred r).and
    (Cut.belowD (RV.const _) (Num.const _) r)

include key y'

theorem dataPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (j : Computes C.o W') (l : Computes C.o F')
    (z : Computes C.o G') (s : Computes C.o S') (i : Computes C.o f)
    (r : Computes C.o U'') (v₀ : Computes C.o g) :
    Computes C.o (fun d => data J O (K' d) (a d) (b d) (T'' d) (W' d) (F' d)
      (G' d) (S' d) (f d) (U'' d) (sample (g d))) := by
  let cap := (ceilingPC J).ap k
  let p := maskPC cap (slicePC J key k c x t l z s i)
  let q := maskPC cap (priorPC J key k c x t l z s i)
  let n := spanPC J k (wPC O y')
  let u := pickPC J O y' key k c x.left l z v₀ s i r
  let d := choicePC J O y' key k c x t l z s i v₀ u
  let w := encodePC (Mesh.countPC n (sizePC J O y' key k c x t l z s i))
    (functionPC J O y' key k c x t l z s i v₀ u)
  let a := LPC J O y' k c x.left l z (midPC s i)
  let b := LPC J O y' k c x.left l z (midPC s i.succ)
  let h := x.left.pair (c.right.left.pair (c.right.right.right.right.pair (j.pair (i.pair (u.pair (a.pair b))))))
  exact p.pair (q.pair (n.pair ((deltaPC c x.left).pair (d.pair (w.pair h)))))

def detail (T : Real M) (d : N M) (U : Real M) :=
  let q := group d
  let k := root J q
  let c := nodeID J q
  let x := args J q
  let t := stack J q
  let j := draw d
  let i := trial d
  data J O k c x t j (level d) (place d) (Allocation.phase J O T (lo x) j) i
    (sampleRank c (lo x) (rankStart J O (lo x) j) i T) U

theorem detailPC (t : Computes C.o K') (d : Computes C.o a) (v₀ : Computes C.o b) :
    Computes C.o (fun r => detail J O (sample (K' r)) (a r) (sample (b r))) := by
  let w := (configPC J).ap d.left
  let x := w.right.right.left
  let i := d.right.right.right.right
  let j := d.right.left
  exact dataPC J O y' key ((pointPC J).left.ap d.left) w.right.left x w.right.right.right j
    d.right.right.left d.right.right.right.left (Allocation.phasePC J O y' x.left j t) i
    (sampleRankPC w.right.left x.left (rankStartPC J O y' x.left j) i t) v₀

end Slots
end Book
end Visits
end MartinLR.Transfer
