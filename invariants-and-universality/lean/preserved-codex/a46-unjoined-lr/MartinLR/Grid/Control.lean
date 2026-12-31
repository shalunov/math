import MartinLR.Grid.Engine
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 345000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

namespace Engine
variable {P : Engine M} {p' : N M} {f' g' : Fn M}

structure Ready (o : Fn M) (P : Engine M) (f g : Fn M) : Prop where
  go : Computes o P.go
  stop : Computes o P.endTree
  power : Computes o P.exponent
  query : Computes o f
  support : Computes o g

theorem Effective.ready (cfg : Effective P w e) (b : N M) :
    Ready (IU823FO.bit w) P (P.query b) (source P.descriptions b) :=
  ⟨cfg.go,cfg.stop,cfg.power,cfg.probe.ap ((kon b).pair ident),sourcePC cfg.table (kon b) ident⟩

namespace Ready
variable (cfg : Ready o P f g)
include cfg

theorem startPC' (k : Computes o B) (x : Computes o F) :
    Computes o (fun i => P.startAt (B i) (F i)) :=
  cfg.go.ap ((kon 1).pair ((rootPC (cfg.power.ap k) x).pair ((preparePC (cfg.power.ap k) x).pair (kon 0))))

theorem sizePC' (v : Computes o V) : Computes o (fun i => sizeAt f (V i)) := by
  have c := v.right.left
  have x := v.right.right.left
  exact lengthPC x.right.right.right.left x.left c.right.left c.right.right.right.right
    (cfg.query.ap (c.right.right.left.pair c.right.right.right.left))

theorem finalPC (k : Computes o F) (v : Computes o V) :
    Computes o (fun i => P.finalAt f (F i) (V i)) :=
  finishPC k (cfg.stop.ap ((kon 0).pair ((storePC (kon 0)
    v.right.left v.right.right.left (cfg.sizePC' v) (kon 0)).pair v.right.right.right))).right.left

theorem stepPC : Computes o (P.continueAt f g) := by
  have c := ident (o:=o) |>.right.left
  have s := cfg.query.ap (c.right.right.left.pair c.right.right.right.left.succ)
  exact cfg.go.ap ((kon 0).pair ((storePC cfg.support c ident.right.right.left
      (cfg.sizePC' ident) s).pair ident.right.right.right))

theorem cursorPC' (k : Computes o B) (x : Computes o F) (j : Computes o H) :
    Computes o (fun i => P.cursor f g (B i) (F i) (H i)) :=
  itPC cfg.stepPC (cfg.startPC' k x) j

theorem cyclePC' (p : Computes o B) (k : Computes o F) (x : Computes o H) :
    Computes o (fun i => P.cycleAt f g (B i) (F i) (H i)) :=
  cfg.finalPC k (cfg.cursorPC' k x (p.look k))

theorem historyPC' (p : Computes o B) (k : Computes o F) :
    Computes o (fun i => P.history f g (B i) (F i)) :=
  k.loop (s:=fun i => P.cycleAt f g (B i)) (kon (Walk.origin M))
    (cfg.cyclePC' (p.ap ident.left) ident.right.left ident.right.right)

theorem pointPC' (p : Computes o B) (k : Computes o F) (j : Computes o H) :
    Computes o (fun i => P.point f g (B i) (F i) (H i)) :=
  cfg.cursorPC' k (cfg.historyPC' p k) j

theorem historyD {I J : Γ → N M} (p : Num A I) (k : Num A J) :
    Num A (fun i => P.history f g (I i) (J i)) := by
  have v := (FnV.fixed (cfg.historyPC' ident.left ident.right).1).call (p.cp k)
  simp only [lo_cp,hi_cp] at v
  exact v

theorem pointD {I J L : Γ → N M} (p : Num A I) (k : Num A J) (l : Num A L) :
    Num A (fun i => P.point f g (I i) (J i) (L i)) := by
  have v := (FnV.fixed (cfg.pointPC' ident.left ident.right.left ident.right.right).1).call (p.cp (k.cp l))
  simp only [lo_cp,hi_cp] at v
  exact v

theorem stepD (p : N M) : Step (P.cycleAt f g p) := by
  intro Γ A I J i x
  have v := (FnV.fixed (cfg.cyclePC' (kon p) ident.left ident.right).1).call (i.cp x)
  simp only [lo_cp,hi_cp] at v
  exact v

theorem zeroH (p) : P.history f g p 0 = Walk.origin M := iter_zero _ (cfg.stepD p)
theorem nextH (p k) :
    P.history f g p (S k) = P.finalAt f k (P.point f g p k (look p k)) :=
  iter_succ _ (cfg.stepD p) k
theorem zeroP (p k) : P.point f g p k 0 = P.startAt k (P.history f g p k) := start cfg.stepPC.1 _
theorem nextP (p k j) : P.point f g p k (S j) = P.continueAt f g (P.point f g p k j) :=
  more cfg.stepPC.1 _ _
end Ready

def Used (f : Fn M) (v n : N M) :=
  leftAt f v ≠ 0 ∧ leftAt f v ≤ n
def Closed (f : Fn M) (v n : N M) :=
  Used f v n ∧ rightAt f v ≠ 0 ∧ rightAt f v ≤ n
def Times (P : Engine M) (f g : Fn M) (p k j n : N M) :=
  Used f (P.point f g p k j) n ∧ ∀ i, i < j → Closed f (P.point f g p k i) n
def Route (P : Engine M) (f g : Fn M) (p k n : N M) :=
  ∀ i, i < k → P.Times f g p i (look p i) n
def Within (P : Engine M) (f g : Fn M) (p k j n : N M) :=
  P.Route f g p k n ∧ P.Times f g p k j n

/-- A comparison between two answer streams. Agreement at right endpoints
is only needed for earlier completions. -/
structure Copies (f g f' g' : Fn M) (n : N M) : Prop where
  times : ∀ i, f i ≠ 0 → f i ≤ n → f i = f' i
  sets : ∀ s, s ≤ n → ∀ l a, full g l a s = full g' l a s
end Engine
end Schedule.Replay
end MartinLR.Grid
