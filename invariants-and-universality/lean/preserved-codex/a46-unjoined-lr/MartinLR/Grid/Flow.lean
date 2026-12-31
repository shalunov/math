import MartinLR.Grid.Depth
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 300000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

structure Course (M : Model.{u}) where
  P : Engine M
  K : Real M
  Z : Real M
  δ : Fn M
  f : Fn M
  g : Fn M
  o : Fn M
  order : Full K
  impl : Implements P K δ
  active : Ready o P f g
  goStep : Inside (tick δ (reserveOp K) 1)
  stopStep : Inside (tick δ (reserveOp K) 0)
  run : (machine K Z δ (leaf f g)).Effective o

namespace Course
variable (C : Course M)
def O := machine C.K C.Z C.δ (leaf C.f C.g)
def carry (b ρ x : N M) := restack (reserveOp C.K) b ρ x
def resumePos (b x t : N M) := C.P.go (resumeAt C.δ 1 b x t)

theorem restart (b u x t : N M) :
    C.P.go (done x (Walk.push b u t)) =
    C.resumePos (onward b) (C.carry b (pred (lo (pred u))) x) t :=
  C.impl.next.step C.goStep (returnTick _ _ _ _ _ _ _)

theorem completeTree (b u x t : N M) :
    C.P.endTree (done x (Walk.push b u t)) =
    C.P.endTree (done (C.carry b (pred (lo (pred u))) x) t) := by
  refine C.impl.terminal.step C.stopStep ?_
  rw [returnTick,resumeAt,ite_eq_right (fun h => nz h.1.symm)]
  rfl

theorem haltVisit (e : C.δ (Walk.key c x) = 0) (t) :
    C.P.go (visit c x t) = visit c x t :=
  C.impl.next.fix C.goStep (by rw [visitTick,descend,ite_eq_left e])

theorem endDone (x) : C.P.endTree (done x 0) = done x 0 := by
  have a : lo (0:N M) ≠ 1 := fun t => nlt (show 1 ≤ (0:N M) by rw [←t];exact lo_le _) one_pos
  exact C.impl.terminal.fix C.stopStep (by rw [doneTick,rise,ite_eq_right a])

theorem resumeD {I B J : Γ → N M} (b : Num A I) (x : Num A B) (t : Num A J) :
    Num A (fun z => C.resumePos (I z) (B z) (J z)) := by
  have r := resumePC C.run.disp 1 ident.left ident.right.left ident.right.right
  have v := (FnV.fixed (C.active.go.ap r).1).call (b.cp (x.cp t))
  simp only [lo_cp,hi_cp] at v
  exact v
end Course

/-- Inductive assertions at a cursor boundary and after the last leaf.
The cursor is obtained by seeking from the actual machine configuration. -/
structure Flow (C : Course M) where
  p : N M
  r : N M
  h : N M
  prior : N M → N M → N M → N M → Prop
  final : N M → N M → Prop
  priorD : ∀ {Γ : Type u} {A : Ctx M Γ} {I J X V : Γ → N M},
    Num A I → Num A J → Num A X → Num A V →
      D A (fun z => prior (I z) (J z) (X z) (V z))
  finalD : ∀ {Γ : Type u} {A : Ctx M Γ} {X V : Γ → N M},
    Num A X → Num A V → D A (fun z => final (X z) (V z))
  forward : ∀ {d a b j x y v}, Before d a b j → Preserves x y →
    prior d a x v → prior b j y v
  after : ∀ {x y v}, Preserves x y → final x v → final y v
  record : ∀ c x t, Walk.height c = h → p+r ≤ dep c → addr c ≤ rank C.Z (dep c) →
    prior (dep c) (addr c) x (visit c x t) →
    let y := leaf C.f C.g (cp c x)
    (addr c < rank C.Z (dep c) → prior (dep c) (S (addr c)) y (C.P.go (done y t))) ∧
    (addr c = rank C.Z (dep c) → final y (C.P.endTree (done y t)))

namespace Flow
variable {C : Course M} (L : Flow C)

def Outcome (c t y : N M) :=
  (addr c < rank C.Z (dep c) → L.prior (dep c) (S (addr c)) y (C.P.go (done y t))) ∧
  (addr c = rank C.Z (dep c) → L.final y (C.P.endTree (done y t)))

def Solved (c v t : N M) := ∃ y, C.O.Reaches v (done y t) ∧ L.Outcome c t y
def Calls (β : N M) := ∀ b x t,
  let c := cp β b
  Deep C.K L.p L.r L.h c → addr c ≤ rank C.Z (dep c) →
  L.prior (dep c) (addr c) x (C.P.go (visit c x t)) → L.Solved c (visit c x t) t

theorem outcomeD {I T Y : Γ → N M} (c : Num A I) (t : Num A T) (y : Num A Y) :
    D A (fun z => L.Outcome (I z) (T z) (Y z)) := by
  let a := c.hi.hi.hi.lo
  let d := c.hi.hi.lo
  let z := rankD (RV.const C.Z) d
  let w := (Num.const (0:N M)).cp (y.cp t)
  exact ((a.lt z).imp (L.priorD d a.s y ((FnV.fixed C.active.go.1).call w))).and
    ((a.eq z).imp (L.finalD y ((FnV.fixed C.active.stop.1).call w)))

theorem solvedD {I J T : Γ → N M} (c : Num A I) (v : Num A J) (t : Num A T) :
    D A (fun z => L.Solved (I z) (J z) (T z)) := by
  let y := Num.norm (V.last A)
  exact D.exN ((Ops.reachesD C.run v.up ((Num.const _).cp (y.cp t.up))).and
    (L.outcomeD c.up t.up y))

theorem callsD : LocalPred M L.Calls := by
  intro Γ A I i
  let c := (i.up.cp (Num.norm (V.last A))).up.up
  let x := (Num.norm (V.last A.up)).up
  let t := Num.norm (V.last A.up.up)
  let v := (Num.const (1:N M)).cp (c.cp (x.cp t))
  let a := c.hi.hi.hi.lo
  let d := c.hi.hi.lo
  apply D.allN
  apply D.allN
  apply D.allN
  apply D.imp (deepD _ _ _ _ c)
  apply D.imp (a.le (rankD (RV.const _) d))
  apply D.imp (L.priorD d a x ((FnV.fixed C.active.go.1).call v))
  exact L.solvedD c v t

theorem prepend {L : Flow C} (q : C.O.Reaches x y) (v : L.Solved c y t) : L.Solved c x t :=
  let ⟨b,u,j⟩ := v
  ⟨b,Ops.chain C.run q u,j⟩
end Flow
end Schedule.Replay
end MartinLR.Grid
