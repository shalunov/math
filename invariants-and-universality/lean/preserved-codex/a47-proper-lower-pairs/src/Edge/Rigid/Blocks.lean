import Edge.Rigid.Display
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

def blockFn (d : N M) (f : Fn M) (i j : N M) := f (Letter.pack d i j)

theorem block_matrix (a : Inside f) (d : N M) : Matrix (blockFn d f) :=
  fun i j => (FnV.fixed a).call (packD d i j)

theorem suffix (a : Inside f) (n k : N M) :
    sigma (plus n k) f = plus (sigma n f) (sigma k (fun i => f (plus n i))) := by
  have y : Inside (fun i => f (plus n i)) := graph_exists
    ((FnV.fixed a).call ((Num.const n).add (Num.norm (V.root M))))
  apply D.ind (r:=fun j => sigma (plus n j) f = plus (sigma n f) (sigma j (fun i => f (plus n i))))
    _ _ _ k
  · let j := Num.norm (V.root M)
    exact (sigmaD ((Num.const n).add j) (FnV.fixed a)).eq
      ((Num.const _).add (sigmaD j (FnV.fixed y)))
  · rw [p0,sigma0 y,p0]
  intro j e
  rw [ps,sigmaS a,sigmaS y,e,add_assoc]

theorem sum_pack (a : Inside f) (n d : N M) :
    sigma (n*d) f = totalMat n d (blockFn d f) := by
  have y := Matrix.total (f:=blockFn d f) (block_matrix a d) d
  unfold totalMat
  apply D.ind (r:=fun j => sigma (j*d) f = sigma j (fun i => sigma d (blockFn d f i))) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (sigmaD (timesD j (Num.const _)) (FnV.fixed a)).eq (sigmaD j (FnV.fixed y))
  · rw [←mul_eq,times0,sigma0 a,sigma0 y]
  intro i e
  rw [←mul_eq,timesS,suffix a,sigmaS y,←e]
  rfl

def child (d : N M) (F : N M → N M → N M) (y v j : N M) := F (Letter.pack d y v) j

theorem child_matrix (a : Matrix F) (d y : N M) : Matrix (child d F y) :=
  fun v j => a (packD d (Num.const y) v) j

def summary (d : N M) (F : N M → N M → N M) (y : N M) := meanSum d (child d F y)

theorem summary_matrix (a : Matrix F) (d : N M) : Matrix (summary d F) := by
  intro Γ A Y J y j
  unfold summary meanSum
  exact sigmaD (A:=A) (Num.const d)
    (F:=fun z i => F (Letter.pack d (Y z) i) (J z))
    (a (packD d y.up (Num.norm (V.last _))) j.up)

theorem mean_pack (a : Matrix F) (n d : N M) : meanSum (n*d) F = meanSum n (summary d F) :=
  funext fun j => sum_pack (col a j) n d

theorem raw_in (a : Matrix F) (q : N M) : Inside (fun i => mass2 q (F i)) :=
  Matrix.total (f:=fun i j => F i j * F i j) (fun i j => timesD (a i j) (a i j)) q

theorem raw_pack (a : Matrix F) (n d q : N M) :
    raw (n*d) q F = sigma n (fun i => raw d q (child d F i)) :=
  sum_pack (raw_in a q) n d

theorem gap_in (a : Matrix F) (b : Matrix G) (q : N M) :
    Inside (fun i => gap q (F i) (G i)) :=
  Matrix.total (f:=fun i j => squareGap (F i j) (G i j)) (fun i j => squareGapD (a i j) (b i j)) q

end Edge.Rigid
