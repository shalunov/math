import MartinLR.Grid.Headers
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

/-- The row list, width, and finite membership decision are all computed
from the same key. Neither of the two array arguments enters this key. -/
structure Catalogue (w : Real M) where
  rows : Fn M
  use : Fn M
  eval : Fn M
  rowsPC : Computes (IU823FO.bit w) rows
  usePC : Computes (IU823FO.bit w) use
  evalPC : Computes (IU823FO.bit w) eval

namespace Catalogue
variable (H : Catalogue w) {D A₀ T T' : Real M} {L J : Fn M}

def keyAt (X : Real M) (n j l : N M) := cp (Cyl X l) (cp (cp n l) j)
def bitsAt (T : Real M) (z i : N M) :=
  if contains (H.rows z) (lo i) then IU823FO.bit T i else 0
def view (T : Real M) (z : N M) := tab (H.use z) (H.bitsAt T z)
def query (A₀ T : Real M) (z b : N M) :=
  H.eval (cp z (cp (Cyl A₀ (H.use z)) (cp (H.view T z) b)))
def admits (X A₀ T : Real M) (n j l b : N M) :=
  Level n b ∧ H.query A₀ T (keyAt X n j l) b = 1

theorem keyPC (x : Computes o (IU823FO.bit X)) (n : Computes o F)
    (j : Computes o G) (l : Computes o L) :
    Computes o (fun i => keyAt X (F i) (G i) (L i)) :=
  (Computes.tab (r:=fun _ => IU823FO.bit X) l (x.ap ident.right)).pair ((n.pair l).pair j)

theorem memberPC (r : Computes o F) (b : Computes o B) :
    Check o (fun i => contains (F i) (B i)) := by
  unfold contains
  apply checkSome _ r.left
  exact Check.eq ((r.ap ident.left).look ident.right) (b.ap ident.left)

theorem viewPC (u : Computes o (IU823FO.bit w)) (z : Computes o F) (t : Computes o G) :
    Computes o (fun i => H.view (sample (G i)) (F i)) := by
  apply Computes.tab (r:=fun i => H.bitsAt (sample (G i)) (F i)) ((u.trans H.usePC).ap z)
  exact (memberPC ((u.trans H.rowsPC).ap (z.ap ident.left)) ident.right.left).choose
    (samplePC (t.ap ident.left) ident.right) (kon 0)

theorem queryPC (u : Computes o (IU823FO.bit w)) (a : Computes o (IU823FO.bit A₀))
    (z : Computes o F) (t : Computes o G) (b : Computes o B) :
    Computes o (fun i => H.query A₀ (sample (G i)) (F i) (B i)) := by
  have first := Computes.tab (r:=fun _ => IU823FO.bit A₀) ((u.trans H.usePC).ap z) (a.ap ident.right)
  exact (u.trans H.evalPC).ap (z.pair (first.pair ((H.viewPC u z t).pair b)))

theorem bitsIn (T : Real M) (z : N M) : Inside (H.bitsAt T z) := by
  have r := Computes.self (bitIn T)
  exact ((memberPC (kon (H.rows z)) ident.left).choose r (kon 0)).1

theorem equal (z : N M) (v : ∀ i, i < H.use z → contains (H.rows z) (lo i) →
      IU823FO.bit T i = IU823FO.bit T' i) (b : N M) (A₀ : Real M) :
    H.query A₀ T z b = H.query A₀ T' z b := by
  have h : H.view T z = H.view T' z := by
    apply tab_mono_eq (H.bitsIn _ _) (H.bitsIn _ _)
    intro i l
    unfold bitsAt
    split
    next g => exact v i l g
    rfl
  rw [query,query,h]

theorem graph (X A₀ T : Real M) {I J L W : Γ → N M}
    (n : Num A I) (j : Num A J) (l : Num A L) (b : Num A W) :
    IU823FO.D A (fun z => H.admits X A₀ T (I z) (J z) (L z) (W z)) := by
  let k := (cylD (RV.const X) l).cp ((n.cp l).cp j)
  let i := Num.norm (IU823FO.V.last A)
  let r := (FnV.fixed H.rowsPC.1).call k
  let t := (FnV.fixed H.usePC.1).call k
  have v : FnV A (fun z => H.bitsAt T (keyAt X (I z) (J z) (L z))) :=
    Num.cond (containsD r.up i.lo) ((FnV.fixed (bitIn T)).call i) (Num.const 0)
  exact (levelD n b).and (((FnV.fixed H.evalPC.1).call
    (k.cp ((cylD (RV.const A₀) t).cp ((t.tab v).cp b)))).eq (Num.const _))
end Catalogue
end Schedule.Replay
end MartinLR.Grid
