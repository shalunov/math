import Edge.Rigid.Bill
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

def block2 (d : N M) (F : N M → N M → N M) (x y : N M) :=
  totalMat d d fun t v => F (Letter.pack d x t) (Letter.pack d y v)

theorem block2_matrix (a : Matrix F) (d : N M) : Matrix (block2 d F) := by
  intro Γ A X Y x y
  unfold block2 totalMat
  let t := Num.norm (V.last A)
  let v := Num.norm (V.last A.up)
  exact sigmaD (A:=A) (Num.const d)
    (F:=fun z t => sigma d (fun v => F (Letter.pack d (X z) t) (Letter.pack d (Y z) v)))
    (sigmaD (A:=A.up) (Num.const d)
      (F:=fun z v => F (Letter.pack d (X z.1) (asN M z.2)) (Letter.pack d (Y z.1) v))
      (a (packD d x.up.up t.up) (packD d y.up.up v)))

theorem total_pack (a : Matrix F) (n d : N M) :
    totalMat (n*d) (n*d) F = totalMat n n (block2 d F) := by
  let w := fun x t y => sigma d (fun v => F (Letter.pack d x t) (Letter.pack d y v))
  have h (x) : Matrix (w x) := by
    intro Γ A T Y t y
    unfold w
    exact sigmaD (A:=A) (Num.const d)
      (F:=fun z v => F (Letter.pack d x (T z)) (Letter.pack d (Y z) v))
      (a (packD d (Num.const _) t.up) (packD d y.up (Num.norm (V.last A))))
  have z : Matrix (block2 d F) := block2_matrix a d
  have r : Matrix (blockFn d (fun x => sigma (n*d) (F x))) := block_matrix (a.total _) d
  unfold totalMat
  rw [sum_pack (a.total _)]
  apply sigma_eq (r.total d) (z.total n)
  intro x _
  apply Eq.trans _ (interchange (f:=w x) (h x) d n)
  apply sigma_eq (r.row x) (Matrix.total (f:=w x) (h x) n)
  exact fun _ _ => sum_pack (a.row _) n d

theorem children_matrix (a : Matrix F) (b : Matrix G) (m : Matrix T) (r : Matrix op)
    (s : Inside f) (d q : N M) : Matrix (children d q F G T op f) := by
  intro Γ A X Y x y
  let t := Num.norm (V.last A)
  let v := Num.norm (V.last A.up)
  let z := fun x y t v => offsetGap q (f (Letter.pack d x t)) (F (Letter.pack d y v))
    (G (Letter.pack d (op x y) (subMap d T x y t v)))
  have U := packD d x.up.up t.up
  have V := packD d y.up.up v
  unfold children bottom totalMat fee blockFn child
  exact sigmaD (A:=A) (Num.const d) (F:=fun i t => sigma d (z (X i) (Y i) t))
    (sigmaD (A:=A.up) (Num.const d) (F:=fun i => z (X i.1) (Y i.1) (asN M i.2))
      (offset_num a b _ ((FnV.fixed s).call U) V
        (packD d (r x.up.up y.up.up) (offD d (m U V)))))

theorem bottom_pack (a : Matrix F) (b : Matrix G) (m : Matrix T) (r : Matrix op)
    (s : Inside f) (q : N M) (w : Refines n d T op) :
    bottom (n*d) q F G T f = totalMat n n (children d q F G T op f) := by
  have A₀ : Matrix (fee q F G T f) := fee_matrix a b m s q
  apply Eq.trans (total_pack A₀ n d)
  apply mat_eq (block2_matrix A₀ d) (children_matrix a b m r s d q)
  intro x lx y ly
  have e : Matrix (fun t v => fee q F G T f (Letter.pack d x t) (Letter.pack d y v)) :=
    fun t v => A₀ (packD d (Num.const _) t) (packD d (Num.const _) v)
  apply mat_eq e (fee_matrix (child_matrix a _ _) (child_matrix b _ _) (sub_matrix m _ _ _)
    (Matrix.row (f:=blockFn d f) (block_matrix s d) x) q)
  intro t lt v lv
  unfold fee child blockFn
  rw [w _ _ _ _ lx ly lt lv]

end Edge.Rigid
