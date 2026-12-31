import MartinLR.Transfer.WordOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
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

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

theorem basePC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b) :
    Computes C.o (fun z => R J (K' z) (a z) (b z)) :=
  powerPC ((resolutionPC J k).cut (c.right.right.left.add
    (depthPC q c.right.left c.right.right.right.right)))

theorem reciprocalPC (c : Computes o a) (b : Fn M) :
    Computes o (fun z => (plan (a z) (b z)).inverse) :=
  powerPC (c.right.left.add (kon 4))

theorem geometryPC (c : Computes o a) (i : Computes o b) :
    Test.Geometry o (fun z => (plan (a z) (b z)).layout) := by
  let s := ((i.add c.right.left).add c.right.right.right.right).add (kon 10)
  let f := powerPC (((mulPC (kon 24) s).add (powerPC (mulPC (kon 36) s))).add (kon 4))
  exact ⟨powerPC (mulPC (kon 14) s),f,mulPC (powerPC (mulPC (kon 8) s)) f⟩

theorem trialsPC (c : Computes o a) (i : Computes o b) :
    Computes o (fun z => (plan (a z) (b z)).trials) :=
  powerPC (mulPC (kon 4) (((i.add c.right.left).add c.right.right.right.right).add (kon 10)))

include y key
theorem resampledPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (i : Computes C.o f) (r : Computes C.o g) (d : Computes C.o L') (v : Computes C.o F') :
    Computes C.o (fun z => resampled J O (sample (L' z)) (sample (F' z))
      (K' z) (a z) (b z) (f z) (g z)) := by
  apply MartinLR.Weighted.sigmaPC (F:=fun z j => portion J (K' z) (a z) (b z) (f z) j *
    wordMass J O (K' z) (g z) j (Cyl (sample (L' z)) (lengthAt J O (K' z) j)) (sample (F' z)))
    (J.lastPC.ap k)
  exact mulPC (portionPC J (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
    (i.ap ident.left) ident.right)
    (wordPC J O y key (k.ap ident.left) (r.ap ident.left) ident.right
      (sampleCyl (d.ap ident.left) (lengthPC J O y (k.ap ident.left) ident.right))
      (v.ap ident.left))

theorem erasedPC (k : Computes C.o K') (c : Computes C.o a)
    (x : Computes C.o b) (t : Computes C.o T'') (i : Computes C.o f)
    (d : Computes C.o L') (v : Computes C.o F') :
    Computes C.o (fun z => erased J O (branch J (K' z) (a z) (b z) (T'' z))
      (sample (L' z)) (sample (F' z)) (K' z) (a z) (lo (b z)) (f z)) := by
  let m := branchPC J k c x t i
  let r := partPC (c.pair (x.left.pair i)) (C.run.disp.ap (keyPC c m))
  let p := mulPC (basePC J k c x.left) (powerPC (spanPC J k (wPC O y)))
  let f := mulPC (kon 16) (reciprocalPC c (fun z => lo (b z)))
  exact (Check.lt p (mulPC f (resampledPC J O y key k c x.left i r.left d v))).choose
    (kon 0) (resampledPC J O y key k c x.left i c.left d v)

end Visits
end MartinLR.Transfer
