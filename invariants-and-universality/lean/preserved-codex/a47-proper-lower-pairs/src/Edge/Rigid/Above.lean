import Edge.Rigid.Double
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

theorem above_matrix (a : Matrix F) (b : Matrix G) (r : Matrix op) (s : Inside f)
    (d q : N M) : Matrix (above d q F G op f) := by
  intro Γ A X Y x y
  let t := Num.norm (V.last A)
  let z := fun x y t => offsetGap q (f (Letter.pack d x t))
    (summary d F y) (summary d G (op x y))
  unfold above top blockFn
  exact sigmaD (A:=A) (Num.const d) (F:=fun i => z (X i) (Y i))
    (offset_num (summary_matrix a d) (summary_matrix b d) q
      ((FnV.fixed s).call (packD d x.up t)) y.up (r x.up y.up))

theorem above_eq (a : Matrix F) (b : Matrix G) (r : Matrix op) (s : Inside f)
    (n d q : N M) :
    totalMat n n (above d q F G op f) =
      nodeCost n q d op (summary d F) (summary d G) (blockFn d f) := by
  have A : Matrix (above d q F G op f) := above_matrix a b r s d q
  have E : Matrix (fun x t =>
      rawGap n q (summary d F) (move op q x (blockFn d f x t) (summary d G))) :=
    node_matrix r (summary_matrix a d) (summary_matrix b d) (block_matrix s d) n q
  apply sigma_eq (A.total n) (E.total d)
  intro x _
  have v : Matrix (fun y t => offsetGap q (f (Letter.pack d x t)) (summary d F y)
      (summary d G (op x y))) :=
    fun y t => offset_num (summary_matrix a d) (summary_matrix b d) _
      ((FnV.fixed s).call (packD d (Num.const _) t)) y (r (Num.const _) y)
  exact interchange v n d

def over (op : N M → N M → N M) (a : Fn M) (x y : N M) := a (op x y)

theorem over_matrix (r : Matrix op) (a : Inside f) : Matrix (over op f) :=
  fun x y => (FnV.fixed a).call (r x y)

theorem over_eq (u : Latin n op) (r : Matrix op) (a : Inside f) :
    totalMat n n (over op f) = n*sigma n f :=
  (sigma_eq (Matrix.total (f:=over op f) (over_matrix r a) n) (inside_const (sigma n f))
    (fun _ l => by_op u r a l)).trans (sum_const _ _)

theorem sum_combine (u : Inside f) (v : Inside a) (w : Inside b) (p : Inside c)
    (n k l r s : N M) (h : ∀ i, i < n → k*f i + l*a i ≤ r*b i + s*c i) :
    k*sigma n f + l*sigma n a ≤ r*sigma n b + s*sigma n c := by
  have z := sigma_mono (add_in (fnProd (inside_const k) u) (fnProd (inside_const l) v))
    (add_in (fnProd (inside_const r) w) (fnProd (inside_const s) p)) h
  rw [sum_add (fnProd (inside_const _) u) (fnProd (inside_const _) v),
    sum_add (fnProd (inside_const _) w) (fnProd (inside_const _) p),
    sum_lmul _ u,sum_lmul _ v,sum_lmul _ w,sum_lmul _ p] at z
  exact z

theorem mat_combine (u : Matrix F) (v : Matrix G) (w : Matrix H) (p : Matrix J)
    (n k l r s : N M) (h : ∀ i j, i < n → j < n → k*F i j + l*G i j ≤ r*H i j + s*J i j) :
    k*totalMat n n F + l*totalMat n n G ≤ r*totalMat n n H + s*totalMat n n J :=
  sum_combine (u.total n) (v.total n) (w.total n) (p.total n) _ _ _ _ _
    (fun i a => sum_combine (u.row i) (v.row i) (w.row i) (p.row i) n _ _ _ _
      (fun j b => h i j a b))

end Edge.Rigid
