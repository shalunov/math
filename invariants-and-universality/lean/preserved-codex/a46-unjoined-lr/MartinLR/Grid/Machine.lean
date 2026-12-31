import MartinLR.Grid.Schedule
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 245000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes

/-- A node consists of its cut, exponent, interval depth, dyadic
    address, and the common table-height exponent of this tree. -/
def node (β r d a h : N M) := cp β (cp r (cp d (cp a h)))
def cutOf (c : N M) := lo c
def exponent (c : N M) := lo (hi c)
def dep (c : N M) := lo (hi (hi c))
def addr (c : N M) := lo (hi (hi (hi c)))
def height (c : N M) := hi (hi (hi (hi c)))

/-- Growing state cp nextIdentifier (cp reservationList data).
    The data slot holds support and the leaf transcript. -/
def advance (x : N M) := cp (S (lo x)) (hi x)
def ledger (x : N M) := lo (hi x)
def key (c x : N M) := cp (cutOf c) (cp (lo (ledger x)) (ledger x))

def child (c i u : N M) :=
  node (S (hi (pred u))) (exponent c + 4*i + 4*S (hi (pred u))) (dep c) (addr c) (height c)

def frame (c i j : N M) := cp c (cp i j)
def index (b : N M) := hi (hi b)
def onward (b : N M) := frame (lo b) (lo (hi b)) (S (index b))
def bits (b : N M) := (childPlan (lo (hi b)) (exponent (lo b)) (height (lo b))).bits
def part (b u : N M) :=
  node (S (hi (pred u))) (exponent (lo b)+8) (dep (lo b)+bits b)
    (boundary (addr (lo b)) (bits b) (index b)) (height (lo b))

def push (b u t : N M) := cp 1 (cp b (cp (pred (lo (pred u))) t))
def resume (b ρ x : N M) := cp (cutOf (lo b)) (cp ρ x)
def visit (c x t : N M) := cp 1 (cp c (cp x t))
def process (b x t : N M) := cp 2 (cp b (cp x t))
def done (x t : N M) := cp 0 (cp x t)

/-- leaf and reserve are total updates of the data record. gate
    is queried only inside the child range. dispatch is the fixed
    well-order operation from Cut.tablePC. -/
structure Ops (M : Model.{u}) where
  dispatch : Fn M
  leaf : Fn M
  reserve : Fn M
  gate : Fn M

namespace Ops
variable (O : Ops M)

def enter (c x t : N M) :=
  let u := O.dispatch (key c x)
  if u = 0 then done (O.leaf (cp c x)) t
  else if lo (pred u) = 0 then visit (child c (lo x) u) (advance x) t
  else process (frame c (lo x) 0) (advance x) t

def splitAt (b x t : N M) :=
  let u := O.dispatch (key (lo b) x)
  if index b < pow (bits b) ∧ O.gate b = 1 then
    visit (part b u) x (push b u t)
  else done x t

def pop (x t : N M) :=
  if lo t = 1 then
    let b := lo (hi t)
    let ρ := lo (hi (hi t))
    process (onward b) (O.reserve (resume b ρ x)) (hi (hi (hi t)))
  else done x t

def step (v : N M) :=
  let x := lo (hi v)
  let y := hi (hi v)
  if lo v = 0 then O.pop x y
  else if lo v = 1 then O.enter x (lo y) (hi y)
  else O.splitAt x (lo y) (hi y)

theorem visit_eq (c x t : N M) : O.step (visit c x t) = O.enter c x t := by
  simp only [step,visit,lo_cp,hi_cp,ite_true,nz,ite_false]

theorem process_eq (b x t : N M) : O.step (process b x t) = O.splitAt b x t := by
  have a : (2:N M) ≠ 0 := sn 1
  have b : (2:N M) ≠ 1 := Ne.symm (ne_of_lt (next 1))
  simp only [step,process,lo_cp,hi_cp,a,b,ite_false]

theorem done_eq (x t : N M) : O.step (done x t) = O.pop x t := by
  simp only [step,done,lo_cp,hi_cp,ite_true]

theorem pop_eq (b u t x : N M) :
    O.step (done x (push b u t)) = process (onward b)
      (O.reserve (resume b (pred (lo (pred u))) x)) t := by
  simp only [done_eq,pop,push,lo_cp,hi_cp,ite_true]

structure Effective (o : Fn M) : Prop where
  disp : Computes o O.dispatch
  leaf : Computes o O.leaf
  reserve : Computes o O.reserve
  gate : Computes o O.gate
end Ops

variable {o F G H P B R : Fn M}

theorem nodePC (b : Computes o B) (r : Computes o R) (d : Computes o F)
    (a : Computes o G) (h : Computes o H) :
    Computes o (fun z => node (B z) (R z) (F z) (G z) (H z)) :=
  b.pair (r.pair (d.pair (a.pair h)))

theorem keyPC (c : Computes o F) (x : Computes o G) :
    Computes o (fun z => key (F z) (G z)) :=
  c.left.pair (x.right.left.left.pair x.right.left)

theorem childPC (c : Computes o F) (i : Computes o G) (u : Computes o H) :
    Computes o (fun z => child (F z) (G z) (H z)) :=
  nodePC u.prev.right.succ ((c.right.left.add (mulPC (kon 4) i)).add
      (mulPC (kon 4) u.prev.right.succ)) c.right.right.left c.right.right.right.left
        c.right.right.right.right

theorem bitsPC (b : Computes o B) : Computes o (fun z => bits (B z)) :=
  depthPC b.right.left b.left.right.left b.left.right.right.right.right

theorem partPC (b : Computes o B) (u : Computes o H) :
    Computes o (fun z => part (B z) (H z)) :=
  nodePC u.prev.right.succ (b.left.right.left.add (kon 8)) (b.left.right.right.left.add (bitsPC b))
    ((mulPC b.left.right.right.right.left (powerPC (bitsPC b))).add b.right.right)
    b.left.right.right.right.right

end Schedule.Walk

end MartinLR.Grid
