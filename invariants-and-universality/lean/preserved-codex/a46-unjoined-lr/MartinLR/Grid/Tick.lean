import MartinLR.Grid.Search
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 270000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp
variable {δ res : Fn M} {μ : N M}

def enterPart (δ : Fn M) (b x t : N M) :=
  let u := δ (Walk.key (lo b) x)
  visit (part b u) x (Walk.push b u t)

def descend (δ : Fn M) (c x t : N M) :=
  let u := δ (Walk.key c x)
  if u = 0 then visit c x t
  else if lo (pred u) = 0 then visit (Walk.child c (lo x) u) (advance x) t
  else enterPart δ (frame c (lo x) 0) (advance x) t

def restack (res : Fn M) (b ρ x : N M) := res (resume b ρ x)
def resumeAt (δ : Fn M) (μ b x t : N M) :=
  if μ = 1 ∧ Walk.index b < pow (bits b) then enterPart δ b x t else done x t

def rise (δ res : Fn M) (μ x t : N M) :=
  if lo t = 1 then
    let b := lo (hi t)
    resumeAt δ μ (onward b) (restack res b (lo (hi (hi t))) x) (hi (hi (hi t)))
  else done x t

/-- Mode one takes the next sibling. Zero closes the current tree.
At an entry the navigation freezes before any endpoint is queried. -/
def tick (δ res : Fn M) (μ v : N M) :=
  let x := lo (hi v)
  let y := hi (hi v)
  if lo v = 1 then descend δ x (lo y) (hi y)
  else if lo v = 0 then rise δ res μ x y else v

theorem enterPartPC (u : Computes o δ) (b : Computes o B) (x : Computes o F)
    (t : Computes o G) : Computes o (fun z => enterPart δ (B z) (F z) (G z)) := by
  have v := u.ap (keyPC b.left x)
  exact (kon 1).pair ((partPC b v).pair (x.pair
    ((kon 1).pair (b.pair (v.prev.left.prev.pair t)))))

theorem descendPC (u : Computes o δ) (c : Computes o B) (x : Computes o F)
    (t : Computes o G) : Computes o (fun z => descend δ (B z) (F z) (G z)) := by
  have v := u.ap (keyPC c x)
  have a := x.left.succ.pair x.right
  exact (Check.eq v (kon 0)).choose ((kon 1).pair (c.pair (x.pair t)))
    ((Check.eq v.prev.left (kon 0)).choose
      ((kon 1).pair ((childPC c x.left v).pair (a.pair t)))
      (enterPartPC u (c.pair (x.left.pair (kon 0))) a t))

theorem resumePC (u : Computes o δ) (μ : N M) (b : Computes o B)
    (x : Computes o F) (t : Computes o G) :
    Computes o (fun z => resumeAt δ μ (B z) (F z) (G z)) := by
  refine (((Check.eq (kon μ) (kon 1)).both (Check.lt b.right.right (powerPC (bitsPC b)))).choose
    (enterPartPC u b x t) ((kon 0).pair (x.pair t))).cong (fun i => ?_)
  unfold resumeAt Walk.index
  split <;> rfl

theorem risePC (u : Computes o δ) (r : Computes o res) (μ : N M)
    (x : Computes o F) (t : Computes o G) :
    Computes o (fun z => rise δ res μ (F z) (G z)) := by
  have b := t.right.left
  have l := b.left.pair (b.right.left.pair b.right.right.succ)
  have y := r.ap (b.left.left.pair (t.right.right.left.pair x))
  exact (Check.eq t.left (kon 1)).choose
    (resumePC u μ l y t.right.right.right) ((kon 0).pair (x.pair t))

theorem tickPC (u : Computes o δ) (r : Computes o res) (μ : N M) :
    Computes o (tick δ res μ) :=
  (Check.eq ident.left (kon 1)).choose
    (descendPC u ident.right.left ident.right.right.left ident.right.right.right)
    ((Check.eq ident.left (kon 0)).choose (risePC u r μ ident.right.left ident.right.right) ident)

theorem visitTick (δ res : Fn M) (μ c x t : N M) :
    tick δ res μ (visit c x t) = descend δ c x t := by
  simp only [tick,visit,lo_cp,hi_cp,ite_true]

theorem doneTick (δ res : Fn M) (μ x t : N M) :
    tick δ res μ (done x t) = rise δ res μ x t := by
  simp only [tick,done,lo_cp,hi_cp,Ne.symm nz,ite_false,ite_true]

theorem returnTick (δ res : Fn M) (μ b u x t : N M) :
    tick δ res μ (done x (Walk.push b u t)) =
    resumeAt δ μ (onward b) (restack res b (pred (lo (pred u))) x) t := by
  rw [doneTick]
  simp only [rise,Walk.push,lo_cp,hi_cp,ite_true]

def Dispatch (K : Real M) (δ : Fn M) :=
  ∀ β n m, Cut.Answer K β n m (δ (cp β (cp n m)))

theorem Dispatch.get (v : Dispatch K δ) (c x : N M) :
    Cut.Answer K (cutOf c) (lo (ledger x)) (ledger x) (δ (Walk.key c x)) := v _ _ _
end Schedule.Replay
end MartinLR.Grid
