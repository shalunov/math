import MartinLR.Transfer.ActualGate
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
variable {a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {K' L' R'' F' G' W' P' H' T'' S' U'' : Fn M}
variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

theorem endPC (s : Computes o f) (i : Computes o g) :
    Computes o (fun r => Spacing.endAt (f r) (g r)) := by
  have p := powerPC s.left
  simp only [Spacing.endAt,radius,←Counting.mul_eq,Limit.mul_bridge]
  exact s.right.add (mulPC i (p.add p))

theorem midPC (s : Computes o f) (i : Computes o g) :
    Computes o (fun r => midAt (f r) (g r)) :=
  (endPC s i).cut (powerPC s.left)

theorem rowsPC (c : Computes o a) (q : Computes o b) :
    Computes o (fun i => Chunks.rows (a i) (b i)) := by
  let s := ((q.add c.right.left).add c.right.right.right.right).add (kon 10)
  simp only [Chunks.rows,Rates.ranks,←Counting.mul_eq,Limit.mul_bridge]
  exact powerPC (mulPC (kon 2) s)

include y key

theorem propPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (i : Computes C.o f) (j : Computes C.o H') :
    Check C.o (fun r => P J O (K' r) (a r) (b r) (F' r) (G' r) (sample (g r)) (f r) (H' r)) :=
  listedPC J O y key k c q (chunkPC c q l) (serialPC (fanPC c q) z i) j v

theorem presentPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (i : Computes C.o f) (j : Computes C.o H') :
    Check C.o (fun r => Chunks.valid J O (K' r) (a r) (b r) (F' r) (G' r)
      (sample (g r)) (f r) (H' r)) := by
  let U := fun r => P J O (K' r) (a r) (b r) (F' r) (G' r) (sample (g r))
  let m := namesPC J O y key k c q l z v i j
  apply Check.both
  · have t : Computes C.o (fun r => tally (U r (f r)) (code (U r) (f r) (H' r))) := by
      apply tallyPC (T:=fun r => U r (f r)) _ m
      exact propPC J O y key (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
        (l.ap ident.left) (z.ap ident.left) (v.ap ident.left) (i.ap ident.left) ident.right
    apply ((propPC J O y key k c q l z v i m).both (Check.eq t j)).congr
    intro r
    constructor
    · exact fun h => ⟨_,h⟩
    intro h
    exact (min_spec (fun w => Words.atD (wordsD J O _ _ _ _ _ _ _)
      (Num.const _) (Num.const _) w) h).1
  have p : Check C.o (fun r => ∀ j, j < S (f r) →
      U r j (Cyl (sample (code (U r) (f r) (H' r))) (L J O (K' r) (a r) (b r) (F' r) (G' r) j))) := by
    apply checkEvery _ i.succ
    exact propPC J O y key (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
      (l.ap ident.left) (z.ap ident.left) (v.ap ident.left) ident.right
      (sampleCyl (m.ap ident.left) (LPC J O y (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
        (l.ap ident.left) (z.ap ident.left) ident.right))
  exact p.congr (fun r => ⟨fun x j h => x j (ltS.mpr h),fun x j h => x j (ltS.mp h)⟩)

theorem availPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (s : Computes C.o S') (i : Computes C.o f) (u : Computes C.o U'') (j : Computes C.o H') :
    Check C.o (fun r => available J O (K' r) (a r) (b r) (F' r) (G' r)
      (S' r) (f r) (U'' r) (sample (g r)) (H' r)) := by
  let n := endPC s i.succ
  exact (Check.lt j (rowsPC c q)).both ((presentPC J O y key k c q l z v n j).both
    (Check.eq (sampleCyl (namesPC J O y key k c q l z v n j)
      (LPC J O y k c q l z (midPC s i))).succ u))

end Book
end Visits
end MartinLR.Transfer

