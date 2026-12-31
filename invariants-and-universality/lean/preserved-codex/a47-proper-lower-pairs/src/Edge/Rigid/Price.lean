import Edge.Rigid.Centered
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

def localCost (q : N M) (op G : N M → N M → N M) (x y : N M) :=
  sigma q fun j => sqDist (G y j) (G (op x y) j)

theorem local_matrix (m : Matrix op) (v : Matrix G) (q : N M) : Matrix (localCost q op G) := by
  intro Γ A X Y x y
  let j := Num.norm (V.last A)
  unfold localCost
  exact sigmaD (A:=A) (Num.const q)
    (F:=fun z j => sqDist (G (Y z) j) (G (op (X z) (Y z)) j))
    (sqD (v y.up j) (v (m x.up y.up) j))

theorem local_eq (m : Matrix op) (v : Matrix G) (q n x : N M) :
    sigma n (localCost q op G x) = cost n q op G G x 0 := by
  have A : Matrix (fun i j => sqDist (G i j) (G (op x i) j)) :=
    fun i j => sqD (v i j) (v (m (Num.const _) i) j)
  have B : Matrix (fun i j => sqDist (G i j) (move op q x 0 G i j)) :=
    sq_matrix v (moving m v _ _ _)
  apply mat_eq A B
  intro i _ j w
  rw [move,cyc_comm,cyc_zero w]

theorem centered_translate (u : Row n q op) (m : Matrix op) (v : Matrix G)
    (c : Center n q G) (l : y < n) :
    n*sigma q (fun j => sqLen (G y j)) ≤ sigma n (fun x => localCost q op G x y) := by
  have r : Matrix (fun i j => sqDist (G y j) (G i j)) :=
    fun i j => sqD (v (Num.const _) j) (v i j)
  have h : Latin n (fun i j => op j i) := by
    constructor
    · exact fun a b => u.latin.closed b a
    intro i j k l a b c d z e
    exact (u.latin.cancel b a d c z.symm e).symm
  apply ll (avg_price v n q c y)
  exact .inl (by_op h (fun i j => m j i) (r.total q) l).symm

theorem centered_total (u : Row n q op) (m : Matrix op) (v : Matrix G)
    (c : Center n q G) : n*energy n q G ≤ sigma n (fun x => cost n q op G G x 0) := by
  have a : Matrix (fun i j => sqLen (G i j)) := fun i j => lenD (v i j)
  have b : Matrix (localCost q op G) := local_matrix m v q
  have d : Matrix (fun i j => localCost q op G j i) := fun i j => b j i
  have f : Inside (fun x => cost n q op G G x 0) :=
    graph_exists (costs m v v n q (Num.norm (V.root M)) (Num.const 0))
  apply ll _ (.inl (sigma_eq (b.total n) f (fun i _ => local_eq m v q n i)))
  apply ll _ (.inl (interchange b n n).symm)
  unfold energy totalMat
  rw [←sum_lmul n (a.total q)]
  exact sigma_mono (fnProd (inside_const n) (a.total q)) (d.total n)
    (fun _ t => centered_translate u m v c t)

def factor (q : N M) := 8+80*pow (q+q)

theorem price_eq (q t : N M) : price q (4*t) = factor q*t := by
  rw [price,factor,←power_right,mul_eq]
  grind only

/-- Uniform spectral loss in the cyclic regular representation, over
literal internally finite alphabets. All energies are unnormalized. -/
theorem contraction (u : Row n q op) (m : Matrix op) (p : Prime q) (a : Matrix F) (b : Matrix G)
    (d : Inside f) (v : ∀ y, y < n → f y < q) (c : Center n q G) :
    n*energy n q G ≤ factor q * bill n q op F G f := by
  have z : Inside (fun x => cost n q op G G x 0) :=
    graph_exists (costs m b b n q (Num.norm (V.root M)) (Num.const 0))
  apply ll (centered_total u m b c)
  apply cancel_factor u.pos
  rw [←price_eq]
  have r := sigma_mono (fnProd (inside_const n) z)
    (inside_const (price q (4*bill n q op F G f))) (n:=n)
    (fun _ l => uniform_pair u m p a b d v l)
  rwa [sum_lmul n z,sum_const] at r

end Edge.Rigid
