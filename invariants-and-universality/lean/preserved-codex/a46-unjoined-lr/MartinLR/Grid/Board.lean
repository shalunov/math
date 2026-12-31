import MartinLR.Grid.Traverse
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

structure Board (C : Course M) where
  k : N M
  init : N M

namespace Board
variable (B : Board C)

def baseDepth := depthAt B.init
def baseAddr := addr (recent B.init)
def exp := C.P.exponent B.k
def lim := limitExp B.baseDepth B.exp
def ht := S (3*B.lim)
def V (i : N M) := C.P.cursor C.f C.g B.k B.init i
def depth (i : N M) := dAt (B.V i)
def left (i : N M) := aAt (B.V i)
def len (i : N M) := sizeAt C.f (B.V i)
def idAt (i : N M) := lo (dataAt (B.V i))

def Listed (i : N M) :=
  B.left i ≤ rank C.Z (B.depth i) ∧ B.baseDepth + B.exp ≤ B.depth i ∧
  Before B.baseDepth B.baseAddr (B.depth i) (B.left i) ∧
  Walk.height (nodeAt (B.V i)) = B.ht ∧ lo B.init ≤ B.idAt i ∧
  ∀ j, j < i → Earlier (B.V j) (B.V i) ∧ B.len j < B.len i ∧ B.idAt j < B.idAt i

def Past (j d a x : N M) :=
  Walk.limit x = B.lim ∧ lo B.init ≤ lo x ∧ Before B.baseDepth B.baseAddr d a ∧
  ∀ i, i < j → B.Listed i ∧ B.left i < rank C.Z (B.depth i) ∧
    Before (B.depth i) (S (B.left i)) d a ∧ B.len i ≤ previous x ∧ B.idAt i < lo x

def Prior (d a x v : N M) := ∃ j, B.V j = v ∧ B.Past j d a x

def Terminal (j : N M) := B.left j = rank C.Z (B.depth j)
def Last (j : N M) := B.Listed j ∧ B.Terminal j ∧
  ∀ i, i < j → B.Listed i ∧ B.left i < rank C.Z (B.depth i)
def Final (y v : N M) := ∃ j, B.Last j ∧ C.P.endAt C.f (B.V j) = v ∧
  recent y = nodeAt (B.V j) ∧ previous y = B.len j ∧ B.idAt j < lo y

theorem vPC : Computes C.o B.V := C.active.cursorPC' (kon _) (kon _) ident
theorem dPC : Computes C.o B.depth := B.vPC.right.left.right.right.left
theorem aPC : Computes C.o B.left := B.vPC.right.left.right.right.right.left
theorem lenPC : Computes C.o B.len := C.active.sizePC' B.vPC
theorem idPC : Computes C.o B.idAt := B.vPC.right.right.left.left

theorem stopPC : Computes C.o (fun i => C.P.endAt C.f (B.V i)) :=
  C.active.stop.ap ((kon 0).pair ((storePC (kon 0) B.vPC.right.left B.vPC.right.right.left
    B.lenPC (kon 0)).pair B.vPC.right.right.right))

theorem beforeD {I J T L : Γ → N M} (d : Num A I) (a : Num A J) (t : Num A T) (b : Num A L) :
    D A (fun z => Before (I z) (J z) (T z) (L z)) :=
  (stretchD a t).le (stretchD b d)

theorem listedD {I : Γ → N M} (i : Num A I) : D A (fun z => B.Listed (I z)) := by
  let d := (FnV.fixed B.dPC.1).call i
  let a := (FnV.fixed B.aPC.1).call i
  let v := (FnV.fixed B.vPC.1).call i
  let n := FnV.fixed B.lenPC.1 (A:=A)
  let w := FnV.fixed B.idPC.1 (A:=A)
  let j := Num.norm (IU823FO.V.last A)
  apply D.and (a.le (rankD (RV.const _) d))
  apply D.and ((Num.const _).le d)
  apply D.and (beforeD (Num.const _) (Num.const _) d a)
  apply D.and (v.hi.lo.hi.hi.hi.hi.eq (Num.const _))
  apply D.and ((Num.const _).le (w.call i))
  apply D.allN
  apply D.imp (j.lt i.up)
  apply D.and (beforeD ((FnV.fixed B.dPC.1).call j) ((FnV.fixed B.aPC.1).call j).s d.up a.up)
  exact ((n.up.call j).lt (n.call i).up).and ((w.up.call j).lt (w.call i).up)

theorem priorD {I J X W : Γ → N M} (d : Num A I) (a : Num A J) (x : Num A X) (v : Num A W) :
    D A (fun z => B.Prior (I z) (J z) (X z) (W z)) := by
  let j := Num.norm (IU823FO.V.last A)
  let i := Num.norm (IU823FO.V.last A.up)
  let h := (FnV.fixed B.dPC.1).call i
  let b := (FnV.fixed B.aPC.1).call i
  apply D.exN
  apply D.and (((FnV.fixed B.vPC.1).call j).eq v.up)
  apply D.and (x.up.hi.hi.hi.hi.lo.eq (Num.const _))
  apply D.and ((Num.const _).le x.up.lo)
  apply D.and (beforeD (Num.const _) (Num.const _) d.up a.up)
  apply D.allN
  apply D.imp (i.lt j.up)
  apply D.and (B.listedD i)
  apply D.and (b.lt (rankD (RV.const _) h))
  apply D.and (beforeD h b.s d.up.up a.up.up)
  exact (((FnV.fixed B.lenPC.1).call i).le x.up.up.hi.hi.hi.lo).and
    (((FnV.fixed B.idPC.1).call i).lt x.up.up.lo)

theorem lastD {I : Γ → N M} (j : Num A I) : D A (fun z => B.Last (I z)) := by
  let i := Num.norm (IU823FO.V.last A)
  apply D.and (B.listedD j)
  apply D.and (((FnV.fixed B.aPC.1).call j).eq (rankD (RV.const _) ((FnV.fixed B.dPC.1).call j)))
  apply D.allN
  exact (i.lt j.up).imp ((B.listedD i).and
    (((FnV.fixed B.aPC.1).call i).lt (rankD (RV.const _) ((FnV.fixed B.dPC.1).call i))))

theorem finalD {I J : Γ → N M} (y : Num A I) (v : Num A J) :
    D A (fun z => B.Final (I z) (J z)) := by
  let j := Num.norm (IU823FO.V.last A)
  apply D.exN
  apply D.and (B.lastD j)
  apply D.and (((FnV.fixed B.stopPC.1).call j).eq v.up)
  apply D.and ((recentD y.up).eq ((FnV.fixed B.vPC.1).call j).hi.lo)
  exact (y.up.hi.hi.hi.lo.eq ((FnV.fixed B.lenPC.1).call j)).and
    (((FnV.fixed B.idPC.1).call j).lt y.up.lo)
end Board
end Schedule.Replay
end MartinLR.Grid
