import Edge.Rigid.Variance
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

def rotateAt (q i : N M) (f : Fn M) (j : N M) := f (cyc q i j)

def offsetGap (q i : N M) (f g : Fn M) := gap q f (rotateAt q i g)

theorem moved_sum (u : Row n q op) (m : Matrix op) (a : Matrix G) (l : x < n) (i : N M) :
    meanSum n (move op q x i G) = rotateAt q i (meanSum n G) := by
  funext j
  exact by_op u.latin m (col a (cyc q i j)) l

theorem move_diff (u : Row n q op) (m : Matrix op) (a : Matrix G) (l : x < n) (i : N M) :
    diffRow n (move op q x i G) = move op q x i (diffRow n G) := by
  funext y j
  rw [diffRow,moved_sum u m a l];rfl

theorem cost_identity (u : Row n q op) (m : Matrix op) (a : Matrix F) (b : Matrix G)
    (l : x < n) (i : N M) :
    cost n q op (diffRow n F) (diffRow n G) x i +
      n*offsetGap q i (meanSum n F) (meanSum n G) =
      n*n*rawGap n q F (move op q x i G) := by
  have h := diff_gap a (moving m b q x i) n q
  rw [move_diff u m b l,moved_sum u m b l] at h
  exact h

def topCost (n q d : N M) (F G H : N M → N M → N M) :=
  totalMat n d fun x t => offsetGap q (H x t) (meanSum n F) (meanSum n G)

def nodeCost (n q d : N M) (op F G H : N M → N M → N M) :=
  totalMat n d fun x t => rawGap n q F (move op q x (H x t) G)

theorem gapD {F₀ G₀ : Γ → Fn M} (a : FnV A F₀) (b : FnV A G₀) (q : N M) :
    Num A (fun z => gap q (F₀ z) (G₀ z)) := by
  unfold gap
  exact sigmaD (A:=A) (Num.const q) (F:=fun z i => squareGap (F₀ z i) (G₀ z i)) (squareGapD a b)

theorem offsetD (a : Inside f) (b : Inside c) (q : N M) (i : Num A p) :
    Num A (fun z => offsetGap q (p z) f c) :=
  gapD (G₀:=fun z => rotateAt q (p z) c) (FnV.fixed a)
    ((FnV.fixed b).call (cycD q i.up (Num.norm (V.last _)))) q

theorem node_matrix (m : Matrix op) (a : Matrix F) (b : Matrix G) (h : Matrix H) (n q : N M) :
    Matrix (fun x t => rawGap n q F (move op q x (H x t) G)) := by
  intro Γ A X T x t
  unfold rawGap
  let w := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  exact sigmaD (A:=A) (Num.const n)
    (F:=fun z i => gap q (F i) (move op q (X z) (H (X z) (T z)) G i))
    (gapD (A:=A.up) (F₀:=fun z => F (asN M z.2))
      (G₀:=fun z => move op q (X z.1) (H (X z.1) (T z.1)) G (asN M z.2))
      (a w.up j) (b (m x.up.up w.up) (cycD q (h x t).up.up j)) q)

end Edge.Rigid
