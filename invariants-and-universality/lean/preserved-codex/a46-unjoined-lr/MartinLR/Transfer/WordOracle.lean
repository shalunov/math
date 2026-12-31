import MartinLR.Transfer.BookOracle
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

include key in
theorem maskedBit (b : Computes C.o a) (w : Computes C.o f) (v : Computes C.o g)
    (j : Computes C.o F') :
    Computes C.o (fun z => IU823FO.bit (fill (Cut.mask C.K (a z))
      (sample (f z)) (sample (g z))) (F' z)) := by
  have m : Check C.o (fun z => Cut.mask C.K (a z) (F' z)) :=
    Test.orPC (Check.eq b (kon _)) (Check.eq (key.ap (j.left.succ.pair b.prev)) (kon _))
  refine (m.choose (samplePC w j) (samplePC v j)).cong fun z => ?_
  rw [fill_bit (Cut.maskD _ _)]

include y key in
theorem hitMask (i : Computes C.o K') (u : Computes C.o L') (b : Computes C.o a)
    (w : Computes C.o f) (v : Computes C.o g) :
    Computes C.o (fun z => Grid.bit (O.clopen.hit (K' z) (L' z) (fill (Cut.mask C.K (a z))
      (sample (f z)) (sample (g z))))) := by
  have l : Computes C.o O.clopen.list := y.symm ▸ O.clopen.lPC
  have h : Computes C.o O.clopen.h := y.symm ▸ O.clopen.hPC
  have p : Computes C.o O.clopen.width := y.symm ▸ O.clopen.wPC
  let B := fun z => IU823FO.bit (fill (Cut.mask C.K (a z)) (sample (f z)) (sample (g z)))
  have c := Computes.tab (r:=B) (p.ap i) (maskedBit key (b.ap ident.left)
    (w.ap ident.left) (v.ap ident.left) ident.right)
  exact Test.bitPC (Clopen.clipPC (l.ap (i.pair c)) (h.ap i) u)

include y key in
theorem wordPC (k : Computes C.o K') (b : Computes C.o a) (j : Computes C.o f)
    (u : Computes C.o L') (v : Computes C.o g) :
    Computes C.o (fun z => wordMass J O (K' z) (a z) (f z) (L' z) (sample (g z))) := by
  let i := (J.rowPC k j).right.right.left.left
  let n := spanPC J k (wPC O y)
  let A := (Alphabet.all C.o).choose_spec.1.ap n
  apply MartinLR.Weighted.sigmaPC (F:=fun z r => Grid.bit (O.clopen.hit
    ((J.board (K' z)).idAt (f z)) (L' z) (fill (Cut.mask C.K (a z))
    (sample (g z)) (Energy.point (coins J O (K' z)) r)))) (powerPC n)
  exact hitMask O y key (i.ap ident.left) (u.ap ident.left) (b.ap ident.left)
    (v.ap ident.left) ((A.ap ident.left).look ident.right)

theorem portionPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (i : Computes C.o f) (j : Computes C.o g) :
    Computes C.o (fun z => portion J (K' z) (a z) (b z) (f z) (g z)) :=
  sharePC J k (partPC (c.pair (q.pair i)) (C.run.disp.ap (keyPC c (kon 0)))) j

include y in
theorem lengthPC (k : Computes C.o K') (i : Computes C.o f) :
    Computes C.o (fun z => lengthAt J O (K' z) (f z)) :=
  (nPC O y).ap (J.rowPC k i).right.right.left.left

include y in
theorem capacityPC (k : Computes C.o K') :
    Computes C.o (fun z => capacity J O (K' z)) :=
  (MartinLR.Weighted.sigmaPC (F:=fun z j => lastWord (lengthAt J O (K' z) j)) (J.lastPC.ap k)
    (lastWordPC (lengthPC J O y (k.ap ident.left) ident.right))).succ

end Visits
end MartinLR.Transfer
