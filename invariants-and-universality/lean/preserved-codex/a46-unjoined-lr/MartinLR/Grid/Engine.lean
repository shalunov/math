import MartinLR.Grid.Supports
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

structure Engine (M : Model.{u}) where
  go : Fn M
  endTree : Fn M
  exponent : Fn M
  probe : Fn M
  descriptions : Fn M

namespace Engine
variable (P : Engine M)
structure Effective (w : Real M) (e : N M) : Prop where
  go : Computes (IU823FO.bit w) P.go
  stop : Computes (IU823FO.bit w) P.endTree
  power : Computes (IU823FO.bit w) P.exponent
  probe : Computes (IU823FO.bit w) P.probe
  table : Computes (IU823FO.bit w) P.descriptions
  first : Probes w e P.probe
  exponents : ∀ i, RootExponent (S i) (P.exponent i)

def query (b : N M) (i : N M) := P.probe (cp b i)
def nodeAt (v : N M) := lo (hi v)
def dataAt (v : N M) := lo (hi (hi v))
def trail (v : N M) := hi (hi (hi v))
def dAt (v : N M) := dep (nodeAt v)
def aAt (v : N M) := addr (nodeAt v)
def leftAt (f : Fn M) (v : N M) := f (cp (dAt v) (aAt v))
def rightAt (f : Fn M) (v : N M) := f (cp (dAt v) (S (aAt v)))
def sizeAt (f : Fn M) (v : N M) := request f (nodeAt v) (dataAt v)
def wordAt (v : N M) := Observations.alphabet M (cp (dAt v) (aAt v))
def depthAt (x : N M) := dep (recent x)
def startAt (k x : N M) := P.go (visit (Walk.root (P.exponent k) x) (prepare (P.exponent k) x) 0)
def continueAt (f g : Fn M) (v : N M) :=
  P.go (done (storeLeaf g (nodeAt v) (dataAt v) (sizeAt f v) (rightAt f v)) (trail v))

/-- No evaluation of rightAt or of any table is needed for this branch. -/
def endAt (f : Fn M) (v : N M) :=
  P.endTree (done (storeLeaf (fun _ => 0) (nodeAt v) (dataAt v) (sizeAt f v) 0) (trail v))
def finalAt (f : Fn M) (k v : N M) := finish k (lo (hi (P.endAt f v)))
def cursor (f g : Fn M) (k x j : N M) :=
  it (P.continueAt f g) (P.startAt k x) j
def cycleAt (f g : Fn M) (p k x : N M) :=
  P.finalAt f k (P.cursor f g k x (look p k))
def history (f g : Fn M) (p k : N M) := iter (origin M) (P.cycleAt f g p) k
def point (f g : Fn M) (p k j : N M) :=
  P.cursor f g k (P.history f g p k) j

def wordPoint (b p k j : N M) :=
  P.point (P.query b) (source P.descriptions b) p k j
def wordHistory (b p k : N M) :=
  P.history (P.query b) (source P.descriptions b) p k

theorem wordPC (v : Computes o V) : Computes o (fun i => wordAt (V i)) :=
  (Observations.alphabetPC o).ap
    (v.right.left.right.right.left.pair v.right.left.right.right.right.left)

theorem startPC (q : Effective P w e) (k : Computes (IU823FO.bit w) B)
    (x : Computes (IU823FO.bit w) F) :
    Computes (IU823FO.bit w) (fun i => P.startAt (B i) (F i)) := by
  have r := q.power.ap k
  exact q.go.ap ((kon 1).pair ((rootPC r x).pair ((preparePC r x).pair (kon 0))))

theorem sizePC (q : Effective P w e) (b : Computes (IU823FO.bit w) B)
    (v : Computes (IU823FO.bit w) V) :
    Computes (IU823FO.bit w) (fun i => sizeAt (P.query (B i)) (V i)) := by
  have c := v.right.left
  have x := v.right.right.left
  exact lengthPC x.right.right.right.left x.left c.right.left c.right.right.right.right
    (q.probe.ap (b.pair (c.right.right.left.pair c.right.right.right.left)))

theorem endPC (q : Effective P w e) (b : Computes (IU823FO.bit w) B)
    (k : Computes (IU823FO.bit w) F) (v : Computes (IU823FO.bit w) V) :
    Computes (IU823FO.bit w) (fun i => P.finalAt (P.query (B i)) (F i) (V i)) :=
  finishPC k (q.stop.ap ((kon 0).pair ((storePC (kon 0)
    v.right.left v.right.right.left (P.sizePC q b v) (kon 0)).pair v.right.right.right))).right.left

theorem nextPC (q : Effective P w e) (b : Computes (IU823FO.bit w) B)
    (v : Computes (IU823FO.bit w) V) :
    Computes (IU823FO.bit w) (fun i =>
      P.continueAt (P.query (B i)) (source P.descriptions (B i)) (V i)) := by
  have c := v.right.left
  have x := v.right.right.left
  have n := P.sizePC q b v
  have s := q.probe.ap (b.pair (c.right.right.left.pair c.right.right.right.left.succ))
  have a := x.right.right.right.right.left
  have y := (Check.eq s (kon 0)).choose (kon 0) (fullPC' q.table b n a s)
  have t := concatPC x.right.right.left y
  have l := (c.pair (x.left.pair (n.pair s))).pair x.right.right.right.right.right
  have z := x.left.succ.pair (x.right.left.pair (t.pair (n.pair (a.pair l))))
  exact q.go.ap ((kon 0).pair (z.pair v.right.right.right))

theorem cursorPC (q : Effective P w e) (b : Computes (IU823FO.bit w) B)
    (k : Computes (IU823FO.bit w) F) (x : Computes (IU823FO.bit w) G)
    (j : Computes (IU823FO.bit w) H) :
    Computes (IU823FO.bit w) (fun i =>
      P.cursor (P.query (B i)) (source P.descriptions (B i)) (F i) (G i) (H i)) :=
  j.loop (s:=fun i _ => P.continueAt (P.query (B i)) (source P.descriptions (B i)))
    (P.startPC q k x) (P.nextPC q (b.ap ident.left) ident.right.right)

theorem historyPC (q : Effective P w e) (b : Computes (IU823FO.bit w) B)
    (p : Computes (IU823FO.bit w) V) (k : Computes (IU823FO.bit w) F) :
    Computes (IU823FO.bit w) (fun i => P.wordHistory (B i) (V i) (F i)) :=
  k.loop (s:=fun i => P.cycleAt (P.query (B i)) (source P.descriptions (B i)) (V i))
    (kon (origin M)) (P.endPC q (b.ap ident.left) ident.right.left
      (P.cursorPC q (b.ap ident.left) ident.right.left ident.right.right
        ((p.ap ident.left).look ident.right.left)))

theorem pointPC (q : Effective P w e) (b : Computes (IU823FO.bit w) B)
    (p : Computes (IU823FO.bit w) V) (k : Computes (IU823FO.bit w) F)
    (j : Computes (IU823FO.bit w) H) :
    Computes (IU823FO.bit w) (fun i => P.wordPoint (B i) (V i) (F i) (H i)) :=
  P.cursorPC q b k (P.historyPC q b p k) j
end Engine
end Schedule.Replay
end MartinLR.Grid
