import MartinLR.Grid.Guard
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

namespace Engine
variable {P : Engine M} {p' : N M} {f' g' : Fn M}

namespace Effective
variable (cfg : Effective P w e)
variable {L J : Fn M}

local notation "PC" => Computes (IU823FO.bit w)
local notation "OK" => Check (IU823FO.bit w)

include cfg
theorem usedPC (b : PC B) (v : PC V) (n : PC F) :
    OK (fun i => Used (P.query (B i)) (V i) (F i)) := by
  have c := v.right.left
  have t := cfg.probe.ap (b.pair (c.right.right.left.pair c.right.right.right.left))
  exact (Check.eq t (kon 0)).neg.both (Check.le t n)

theorem closedPC (b : PC B) (v : PC V) (n : PC F) :
    OK (fun i => Closed (P.query (B i)) (V i) (F i)) := by
  have c := v.right.left
  have t := cfg.probe.ap (b.pair (c.right.right.left.pair c.right.right.right.left.succ))
  exact (cfg.usedPC b v n).both ((Check.eq t (kon 0)).neg.both (Check.le t n))

theorem timesPC (b : PC B) (p : PC V) (k : PC F) (j : PC G) (n : PC H) :
    OK (fun i => P.Times (P.query (B i)) (source P.descriptions (B i)) (V i) (F i) (G i) (H i)) := by
  apply Check.both (cfg.usedPC b (P.pointPC cfg b p k j) n)
  apply checkEvery _ j
  exact cfg.closedPC (b.ap ident.left) (P.pointPC cfg (b.ap ident.left) (p.ap ident.left)
    (k.ap ident.left) ident.right) (n.ap ident.left)

theorem withinPC (b : PC B) (p : PC V) (k : PC F) (j : PC G) (n : PC H) :
    OK (fun i => P.Within (P.query (B i)) (source P.descriptions (B i)) (V i) (F i) (G i) (H i)) := by
  apply Check.both _ (cfg.timesPC b p k j n)
  apply checkEvery _ k
  exact cfg.timesPC (b.ap ident.left) (p.ap ident.left) ident.right
    ((p.ap ident.left).look ident.right) (n.ap ident.left)

theorem orderPC (b : PC B) (p : PC V) (k : PC F) (j : PC G) :
    OK (fun i => P.Ordered (P.query (B i)) (source P.descriptions (B i)) (V i) (F i) (G i)) := by
  unfold Ordered
  apply checkEvery _ j
  have x := P.pointPC cfg (b.ap ident.left) (p.ap ident.left) (k.ap ident.left) ident.right
  have y := (P.pointPC cfg b p k j).ap ident.left
  exact Check.le (shiftPC x.right.left.right.right.right.left.succ y.right.left.right.right.left)
    (shiftPC y.right.left.right.right.right.left x.right.left.right.right.left)

theorem lineagePC (b : PC B) (p : PC V) (k : PC F) (v : PC G) (d : PC H) :
    OK (fun i => P.Lineage (P.query (B i)) (source P.descriptions (B i)) (V i) (F i) (G i) (H i)) := by
  unfold Lineage
  apply checkEvery _ k
  have j := (p.ap ident.left).look ident.right
  have u := P.pointPC cfg (b.ap ident.left) (p.ap ident.left) ident.right j
  have h := u.right.left.right.right.left
  exact (cfg.orderPC (b.ap ident.left) (p.ap ident.left) ident.right j).both
    ((Check.le h (d.ap ident.left)).both (Check.eq
      (Lex.numberPC h (wordPC (v.ap ident.left))) u.right.left.right.right.right.left))

theorem shapePC (b : PC B) (p : PC V) (k : PC F) (j : PC G) :
    OK (fun i => P.Shape (P.query (B i)) (source P.descriptions (B i)) (V i) (F i) (G i)) := by
  have y := P.pointPC cfg b p k j
  have d := (recentPC (P.historyPC cfg b p k)).right.right.left
  have h := y.right.left.right.right.left
  exact (Check.lt y.right.left.right.right.right.left (powerPC h)).both
    ((Check.le (d.add (cfg.power.ap k)) h).both
      ((cfg.orderPC b p k j).both (cfg.lineagePC b p k y d)))

theorem goodPC (b : PC B) (p : PC V) (k : PC F) (j : PC G) (s : PC H) :
    OK (fun i => P.Good (P.query (B i)) (source P.descriptions (B i)) (V i) (F i) (G i) (H i)) := by
  have y := P.pointPC cfg b p k j
  have n := P.sizePC cfg b y
  apply Check.both (Check.le n s)
  apply Check.both (Check.le y.right.left.right.right.left s)
  apply Check.both (cfg.withinPC b p k j n)
  apply Check.both (cfg.shapePC b p k j)
  apply checkEvery _ j
  exact Check.le (P.sizePC cfg (b.ap ident.left) (P.pointPC cfg
    (b.ap ident.left) (p.ap ident.left) (k.ap ident.left) ident.right)) (n.ap ident.left)

theorem passPC (b : PC B) (p : PC V) (k : PC F) (j : PC G) (s : PC H) :
    OK (fun i => P.Pass (P.query (B i)) (source P.descriptions (B i)) (V i) (F i) (G i) (H i)) := by
  apply Check.both (Check.lt p s)
  apply Check.both (Check.lt j s)
  apply Check.both (Check.eq (Reader.previousPC k p) p)
  apply checkEvery _ j.succ
  exact cfg.goodPC (b.ap ident.left) (p.ap ident.left) (k.ap ident.left) ident.right (s.ap ident.left)

theorem program : PC P.reader := by
  have b := ident (o:=IU823FO.bit w) |>.left
  have p := ident (o:=IU823FO.bit w) |>.right.right.right.left
  have k := ident (o:=IU823FO.bit w) |>.right.left
  have j := ident (o:=IU823FO.bit w) |>.right.right.right.right
  have s := ident (o:=IU823FO.bit w) |>.right.right.left
  have y := P.pointPC cfg b p k j
  have d := (recentPC (P.historyPC cfg b p k)).right.right.left
  have v := (kon 1).pair (d.pair ((wordPC y).pair
    ((P.sizePC cfg b y).pair y.right.left.right.right.right.left.succ)))
  exact (cfg.passPC b p k j s).choose v (kon 0)
end Effective
end Engine
end Schedule.Replay
end MartinLR.Grid
