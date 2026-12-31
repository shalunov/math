import Edge.Rigid.Blocks
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge.Rigid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w q r x y z : N M} {a b c f o : Fn M}
variable {p p' : Γ → N M}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
open Directed.Product Directed.Product.Letter Directed.Product.PrimeRow
set_option maxHeartbeats 75000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor

variable {T : N M → N M → N M}

def fee (q : N M) (F G T : N M → N M → N M) (f : Fn M) (x y : N M) :=
  offsetGap q (f x) (F y) (G (T x y))

def bottom (n q : N M) (F G T : N M → N M → N M) (f : Fn M) := totalMat n n (fee q F G T f)
def top (n q : N M) (F G : N M → N M → N M) (f : Fn M) :=
  sigma n (fun x => offsetGap q (f x) (meanSum n F) (meanSum n G))

def Outcome (n q : N M) (F G T : N M → N M → N M) (f : Fn M) :=
  n*(n*raw n q G)+factor q*top n q F G f ≤
    factor q*(n*bottom n q F G T f)+n*base2 n q G

theorem offset_num (a : Matrix F) (b : Matrix G) {p₀ : Γ → N M}
    (q : N M) (x : Num A p) (y : Num A p') (z : Num A p₀) :
    Num A (fun i => offsetGap q (p i) (F (p' i)) (G (p₀ i))) :=
  let j := Num.norm (V.last A)
  gapD (A:=A) (F₀:=fun i => F (p' i)) (G₀:=fun i => rotateAt q (p i) (G (p₀ i)))
    (a y.up j) (b z.up (cycD q x.up j)) q

theorem fee_matrix (a : Matrix F) (b : Matrix G) (m : Matrix T) (s : Inside f) (q : N M) :
    Matrix (fee q F G T f) :=
  fun x y => offset_num a b q ((FnV.fixed s).call x) y (m x y)

theorem top_pack (a : Matrix F) (b : Matrix G) (s : Inside f) (n d q : N M) :
    top (n*d) q F G f = topCost n q d (summary d F) (summary d G) (blockFn d f) := by
  have z : Inside (fun x => offsetGap q (f x) (meanSum (n*d) F) (meanSum (n*d) G)) :=
    graph_exists (offsetD (mean_in a _) (mean_in b _) q ((FnV.fixed s).call (Num.norm (V.root M))))
  unfold top
  rw [sum_pack z,mean_pack a,mean_pack b]
  rfl

def subMap (d : N M) (T : N M → N M → N M) (x y t v : N M) :=
  Letter.offset d (T (Letter.pack d x t) (Letter.pack d y v))

theorem sub_matrix (m : Matrix T) (d x y : N M) : Matrix (subMap d T x y) :=
  fun t v => offD _ (m (packD d (Num.const x) t) (packD d (Num.const y) v))

def Refines (n d : N M) (T op : N M → N M → N M) :=
  ∀ x y t v, x < n → y < n → t < d → v < d →
    T (Letter.pack d x t) (Letter.pack d y v) = Letter.pack d (op x y) (subMap d T x y t v)

def children (d q : N M) (F G T op : N M → N M → N M) (f : Fn M) (x y : N M) :=
  bottom d q (child d F y) (child d G (op x y)) (subMap d T x y) (blockFn d f x)

def above (d q : N M) (F G op : N M → N M → N M) (f : Fn M) (x y : N M) :=
  top d q (child d F y) (child d G (op x y)) (blockFn d f x)

end Edge.Rigid
