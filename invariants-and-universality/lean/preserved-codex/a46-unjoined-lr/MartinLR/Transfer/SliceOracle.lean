import MartinLR.Transfer.PutOracle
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

theorem belowPC (u : Computes o (IU823FO.bit K)) (a' : Computes o a) (i : Computes o f) :
    Check o (fun r => Cut.below K (a r) (f r)) :=
  Test.orPC (Check.eq a' (kon 0)) (Register.ltPC u i a'.prev)

include key in
theorem slicePC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G')
    (s : Computes C.o S') (i : Computes C.o f) :
    Register.Property C.o (fun r => slice J (branch J (K' r) (a r) (b r) (T'' r))
      (K' r) (a r) (lo (b r)) (F' r) (G' r) (S' r) (f r)) := by
  let m := chunkPC c x.left l
  let h := fanPC c x.left
  let n := mulPC (serialPC h z (endPC s i).succ) m
  let e := mulPC (serialPC h z (endPC s i.succ)).succ m
  let u := (C.run.disp.ap (keyPC c (branchPC J k c x t n))).prev.right.succ
  exact (usedPC J (k.ap ident.left) (c.ap ident.left) (x.left.ap ident.left)
    (e.ap ident.left) ident.right).both
    ((belowPC key (c.left.ap ident.left) ident.right).both
      (belowPC key (u.ap ident.left) ident.right).neg)

include y key

theorem sizePC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G')
    (s : Computes C.o S') (i : Computes C.o f) :
    Computes C.o (fun r => sizeAt J O (branch J (K' r) (a r) (b r) (T'' r))
      (K' r) (a r) (lo (b r)) (F' r) (G' r) (S' r) (f r)) :=
  tallyPC (T:=fun r => slice J (branch J (K' r) (a r) (b r) (T'' r))
      (K' r) (a r) (lo (b r)) (F' r) (G' r) (S' r) (f r))
    (slicePC J key k c x t l z s i) (spanPC J k (wPC O y))

theorem refinePC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G')
    (s : Computes C.o S') (i : Computes C.o f)
    (v : Computes C.o g) (m : Computes C.o W') :
    Computes C.o (fun r => refineAt J O (branch J (K' r) (a r) (b r) (T'' r))
      (K' r) (a r) (lo (b r)) (F' r) (G' r) (S' r) (f r) (W' r) (sample (g r))) :=
  let n := spanPC J k (wPC O y)
  Register.encodePC key (slicePC J key k c x t l z s i) n (n.add m) v

theorem functionPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G')
    (s : Computes C.o S') (i : Computes C.o f)
    (v : Computes C.o g) (u : Computes C.o U'') :
    Test.PC2 C.o (fun r => function J O (branch J (K' r) (a r) (b r) (T'' r))
      (K' r) (a r) (lo (b r)) (F' r) (G' r) (S' r) (f r) (U'' r) (sample (g r))) := by
  let d := slicePC J key k c x t l z s i
  let n := (spanPC J k (wPC O y)).ap ident.left
  let R := Register.putPC key (d.pre ident.left) n n ident.right (v.ap ident.left)
  refine (outputPC J O y key (k.ap ident.left) (c.ap ident.left) (x.ap ident.left)
    (t.ap ident.left) (l.ap ident.left) (z.ap ident.left) (R.cylinder n)
    (s.ap ident.left) (i.ap ident.left) (u.ap ident.left)).cong fun r => ?_
  exact output_local J O (branchIn J _ _ _ _)
    (fun _ b => (agreeCyl (sample_mem _) _ b).symm) _ _ _ _ _ _ _

theorem choicePC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o T'') (l : Computes C.o F') (z : Computes C.o G')
    (s : Computes C.o S') (i : Computes C.o f)
    (v : Computes C.o g) (u : Computes C.o U'') :
    Computes C.o (fun r => choice J O (branch J (K' r) (a r) (b r) (T'' r))
      (K' r) (a r) (lo (b r)) (F' r) (G' r) (S' r) (f r) (U'' r) (sample (g r))) :=
  Register.Threshold.choosePC (sizePC J O y key k c x t l z s i)
    (spanPC J k (wPC O y)) (functionPC J O y key k c x t l z s i v u)

end Book
end Visits
end MartinLR.Transfer
