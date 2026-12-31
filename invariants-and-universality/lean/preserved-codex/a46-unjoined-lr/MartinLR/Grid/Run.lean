import MartinLR.Grid.Machine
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

namespace Schedule.Walk.Ops
open Computes
variable {o F G H V' : Fn M} {O : Ops M}

theorem enterPC (q : O.Effective o) (c : Computes o F) (x : Computes o G) (t : Computes o H) :
    Computes o (fun z => O.enter (F z) (G z) (H z)) := by
  have u := q.disp.ap (keyPC c x)
  have a := x.left.succ.pair x.right
  have y := (kon (1:N M)).pair ((childPC c x.left u).pair (a.pair t))
  have z := (kon (2:N M)).pair ((c.pair (x.left.pair (kon 0))).pair (a.pair t))
  exact (Check.eq u (kon 0)).choose ((kon 0).pair ((q.leaf.ap (c.pair x)).pair t))
    ((Check.eq u.prev.left (kon 0)).choose y z)

theorem splitPC (q : O.Effective o) (b : Computes o F) (x : Computes o G) (t : Computes o H) :
    Computes o (fun z => O.splitAt (F z) (G z) (H z)) := by
  have u := q.disp.ap (keyPC b.left x)
  have d := (kon (1:N M)).pair (b.pair (u.prev.left.prev.pair t))
  have a := (kon (1:N M)).pair ((partPC b u).pair (x.pair d))
  refine (((Check.lt b.right.right (powerPC (bitsPC b))).both
    (Check.eq (q.gate.ap b) (kon 1))).choose a ((kon 0).pair (x.pair t))).cong fun i => ?_
  unfold splitAt index visit push done
  split <;> rfl

theorem popPC (q : O.Effective o) (x : Computes o F) (t : Computes o G) :
    Computes o (fun z => O.pop (F z) (G z)) := by
  have b := t.right.left
  have y := b.left.pair (b.right.left.pair b.right.right.succ)
  have z := q.reserve.ap (b.left.left.pair (t.right.right.left.pair x))
  exact (Check.eq t.left (kon 1)).choose
    ((kon 2).pair (y.pair (z.pair t.right.right.right))) ((kon 0).pair (x.pair t))

theorem stepPC (q : O.Effective o) : Computes o O.step :=
  (Check.eq ident.left (kon 0)).choose (popPC q ident.right.left ident.right.right)
    ((Check.eq ident.left (kon 1)).choose
      (enterPC q ident.right.left ident.right.right.left ident.right.right.right)
      (splitPC q ident.right.left ident.right.right.left ident.right.right.right))

def run (O : Ops M) (x n : N M) := iter x (fun _ => O.step) n

theorem runPC (q : O.Effective o) (x : Computes o F) (n : Computes o G) :
    Computes o (fun z => O.run (F z) (G z)) :=
  n.loop (s:=fun _ _ => O.step) x ((stepPC q).ap ident.right.right)

theorem stepD (q : O.Effective o) : Step (fun _ => O.step) :=
  fun _ x => (FnV.fixed (stepPC q).1).call x

theorem runD {X Y : Γ → N M} (q : O.Effective o) (x : Num A X) (n : Num A Y) :
    Num A (fun z => O.run (X z) (Y z)) :=
  Num.iter (s:=fun _ _ => O.step) x n (stepD q (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem start (q : O.Effective o) (x : N M) : O.run x 0 = x := iter_zero x (stepD q)
theorem more (q : O.Effective o) (x i : N M) :
    O.run x (S i) = O.step (O.run x i) := iter_succ _ (stepD q) _

theorem follow (q : O.Effective o) (x i j : N M) :
    O.run x (i+j) = O.run (O.run x i) j := by
  apply D.ind (r:=fun j => O.run x (i+j) = O.run (O.run x i) j) _ _ _ j
  · let y := Num.norm (V.root M)
    exact (runD q (Num.const _) ((Num.const i).add y)).eq (runD q (Num.const _) y)
  · rw [show i+0 = i from p0 _,start q]
  intro n ih
  rw [show i+S n = S (i+n) from ps _ _,more q,more q,ih]

def Reaches (O : Ops M) (x y : N M) := ∃ n, O.run x n = y
theorem reachesD {X Y : Γ → N M} (q : O.Effective o) (x : Num A X) (y : Num A Y) :
    D A (fun z => O.Reaches (X z) (Y z)) := by
  apply D.exN
  exact (runD q x.up (Num.norm (V.last A))).eq y.up

theorem one (q : O.Effective o) (a : O.step x = y) : O.Reaches x y :=
  ⟨S 0,by rw [more q,start q,a]⟩

theorem chain (q : O.Effective o) (a : O.Reaches x y) (b : O.Reaches y z) :
    O.Reaches x z := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,follow q _ _ _⟩
end Schedule.Walk.Ops

end MartinLR.Grid
