import MartinLR.Transfer.FixedTrialCost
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

def rankStart (q j : N M) :=
  Allocation.start J O q j + Allocation.pairBits (Allocation.scale J q)

def BadDraw (k c x t σ m j : N M) (T : Real M) :=
  ∃ l z, Allocation.At J O k c (lo x) j l z T ∧
    Short J O k c x t l z (Allocation.phase J O T (lo x) j) (rankStart J O (lo x) j)
      (look (look σ l) z) m T

def Failed (k c x t σ m : N M) (T : Real M) :=
  ∃ j, j<blocks J (lo x) ∧ BadDraw J O k c x t σ m j T

theorem quotaPC (s : Computes o f) :
    Computes o (fun z => Prediction.quota (f z)) := by
  simp only [Rates.quota_eq,←Counting.mul_eq,Limit.mul_bridge]
  exact powerPC ((mulPC (kon 6) s).cut (kon 5))

theorem countPC (c : Computes o a) (q : Computes o b) :
    Computes o (fun z => Schedule.lanes (plan (a z) (b z)).s) :=
  powerPC (mulPC (kon 24) (Allocation.scalePC c q))

include y in
theorem rankStartPC (q : Computes C.o b) (j : Computes C.o f) :
    Computes C.o (fun r => rankStart J O (b r) (f r)) :=
  let w := (sPC J).ap q
  (Allocation.startPC J O y q j).add ((mulPC (kon 36) w).add (Allocation.offsetPC w))

include y key

theorem shortPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G')
    (s : Computes C.o S') (p : Computes C.o P') (σ : Computes C.o U'')
    (m : Computes C.o W') (v : Computes C.o g) :
    Check C.o (fun r => Short J O (K' r) (a r) (b r) (T'' r) (F' r) (G' r)
      (S' r) (P' r) (U'' r) (W' r) (sample (g r))) := by
  apply checkSome _ (rowsPC c x.left)
  apply Check.lt _ ((quotaPC (Allocation.scalePC c x.left)).ap ident.left)
  apply tallyPC (T:=fun j i => mark J O (K' (lo j)) (a (lo j)) (b (lo j)) (T'' (lo j))
    (F' (lo j)) (G' (lo j)) (S' (lo j)) (P' (lo j)) (U'' (lo j)) (W' (lo j)) (hi j) i (sample (g (lo j))))
    _ ((countPC c x.left).ap ident.left)
  let d := (ident (o:=C.o)).left.left
  exact awardPC J O y key (k.ap d) (c.ap d) (x.ap d) (t.ap d)
    (l.ap d) (z.ap d) (s.ap d) ident.right (v.ap d) (p.ap d) ident.left.right
    (m.ap d) (Check.eq ((σ.ap d).look ident.right) (kon 1))

theorem badDrawPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (σ : Computes C.o U'') (m : Computes C.o W')
    (j : Computes C.o f) (v : Computes C.o g) :
    Check C.o (fun r => BadDraw J O (K' r) (a r) (b r) (T'' r) (U'' r) (W' r)
      (f r) (sample (g r))) := by
  let W := fun r l z => Allocation.At J O (K' r) (a r) (lo (b r)) (f r) l z (sample (g r)) ∧
    Short J O (K' r) (a r) (b r) (T'' r) l z (Allocation.phase J O (sample (g r)) (lo (b r)) (f r))
      (rankStart J O (lo (b r)) (f r)) (look (look (U'' r) l) z) (W' r) (sample (g r))
  let P := fun r => (plan (a r) (lo (b r))).layout
  have h : Check C.o (fun r => ∃ l, l<(P r).depth ∧ ∃ z, z<(P r).count (S l) ∧ W r l z) := by
    let e := geometryPC c x.left
    apply checkSome _ e.depth
    apply checkSome _ (e.up.count ident.right.succ)
    let d := (ident (o:=C.o)).left.left
    let p := ((rollPC J O y v x.left).look j).ap d
    exact ((e.up.up.pick p ident.left.right ident.right).both
      (Allocation.readyPC J (k.ap d) (c.ap d) (x.left.ap d) ident.left.right ident.right)).both
      (shortPC J O y key (k.ap d) (c.ap d) (x.ap d) (t.ap d) ident.left.right ident.right
        ((Allocation.phasePC J O y x.left j v).ap d) ((rankStartPC J O y x.left j).ap d)
        (((σ.ap d).look ident.left.right).look ident.right) (m.ap d) (v.ap d))
  apply h.congr
  intro z
  constructor
  · rintro ⟨l,_,i,_,p⟩
    exact ⟨l,i,p⟩
  rintro ⟨l,i,p⟩
  exact ⟨l,p.1.1.1,i,p.1.1.2.1,p⟩

theorem failedPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (σ : Computes C.o U'') (m : Computes C.o W') (v : Computes C.o g) :
    Check C.o (fun r => Failed J O (K' r) (a r) (b r) (T'' r) (U'' r) (W' r) (sample (g r))) := by
  apply checkSome _ ((blocksPC J).ap x.left)
  exact badDrawPC J O y key (k.ap ident.left) (c.ap ident.left) (x.ap ident.left) (t.ap ident.left)
    (σ.ap ident.left) (m.ap ident.left) ident.right (v.ap ident.left)

end Book
end Visits
end MartinLR.Transfer
