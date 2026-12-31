import MartinLR.Transfer.Kernel

/-! Append one row in ordinal order. The transition at the output
prefix j uses the conditional masses of its m children. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

def fiber (m : N M) (f : Fn M) (j z : N M) := m*f (j*m+z)
def move (m : N M) (f : Fn M) (j : N M) :=
  Overlap.joint (Grid.block f m j) (fiber m f j)

theorem fiberD (m : N M) (d : Inside f) : Block.Table (fiber m f) :=
  fun j z => timesD (Num.const _)
    ((FnV.fixed d).call ((timesD j (Num.const m)).add z))

theorem fiber_sum (m : N M) (d : Inside f) (j) :
    sigma m (fiber m f j) = m*Grid.block f m j := by
  have p : Inside (fun z => f (j*m+z)) :=
    graph_exists ((FnV.fixed d).call ((Num.const _).add (Num.norm (V.root M))))
  exact sum_lmul _ p m

theorem moveD (m : N M) (d : Inside f) (j : Num A J) (r : Num A I) (s : Num A K) :
    Num A (fun z => move m f (J z) (I z) (K z)) := by
  let a := blockD (FnV.fixed d) (Num.const m) j
  have b : FnV A (fun z => fiber m f (J z)) :=
    fiberD m d j.up (Num.norm (V.last A))
  exact Overlap.overlapD (timesD r a) ((timesD r a).add a)
    (sigmaD s b) (sigmaD s.s b)

theorem move_row (d : Inside f) (j) (u : r<m) :
    sigma m (move m f j r) = Grid.block f m j :=
  Overlap.row (Block.Table.row (fiberD m d) j) (fiber_sum m d j) u

theorem move_col (d : Inside f) (j) (v : s<m) :
    sigma m (fun r => move m f j r s) = m*f (j*m+s) :=
  Overlap.column (Block.Table.row (fiberD m d) j) (fiber_sum m d j) v

def nextWeight (H : N M → Fn M) (g f : Fn M) (m i r j s : N M) :=
  H i j * g j * move m f j r s

def extend (H : N M → Fn M) (g f : Fn M) (n m : N M) (x y : N M) :=
  flat n m (fun i r => flat n m (nextWeight H g f m i r) y) x

theorem defined (h : Block.Table H) (e : Inside g) (d : Inside f) (n m) :
    Block.Table (extend H g f n m) := by
  intro Γ A X Y x y
  let i := Num.norm (V.last A)
  let r := Num.norm (V.last A.up)
  let j := Num.norm (V.last A.up.up)
  let s := Num.norm (V.last A.up.up.up)
  exact flatD (V:=fun z i r => flat n m (nextWeight H g f m i r) (Y z)) _ _
    (flatD (A:=A.up.up) (V:=fun z => nextWeight H g f m (asN M z.1.2) (asN M z.2)) _ _
      (timesD (timesD (h i.up.up.up j.up) ((FnV.fixed e).call j.up))
        (moveD m d j.up r.up.up s)) y.up.up) x

theorem entry (h : Block.Table H) (e : Inside g) (d : Inside f)
    (a : i<n) (b : r<m) (c : j<n) (z : s<m) :
    extend H g f n m (i*m+r) (j*m+s) = H i j*g j*move m f j r s := by
  unfold extend
  rw [flat_entry (V:=fun i r => flat n m (nextWeight H g f m i r) (j*m+s)) _ a b]
  · exact flat_entry (V:=nextWeight H g f m i r)
      (fun j s => timesD (timesD (h (Num.const _) j) ((FnV.fixed e).call j))
        (moveD m d j (Num.const _) s)) c z
  intro Γ A I R u v
  let p := Num.norm (V.last A)
  let q := Num.norm (V.last A.up)
  exact flatD (V:=fun z => nextWeight H g f m (I z) (R z)) _ _
    (timesD (timesD (h u.up.up p.up) ((FnV.fixed e).call p.up))
      (moveD m d p.up v.up.up q)) (Num.const _)

end Kernel
end CDF
end MartinLR.Transfer

