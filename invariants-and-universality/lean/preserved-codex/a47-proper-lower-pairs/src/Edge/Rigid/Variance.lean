import Edge.Rigid.Innovate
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

def mass2 (q : N M) (f : Fn M) := sigma q (fun j => f j*f j)
def base2 (n q : N M) (F : N M → N M → N M) := mass2 q (meanSum n F)
def raw (n q : N M) (F : N M → N M → N M) := sigma n fun i => mass2 q (F i)

def gap (q : N M) (f g : Fn M) := sigma q (fun j => squareGap (f j) (g j))

def rawGap (n q : N M) (F G : N M → N M → N M) := sigma n fun i => gap q (F i) (G i)

theorem mean_in (a : Matrix F) (n : N M) : Inside (meanSum n F) :=
  graph_exists (meanD a _ (Num.norm (V.root M)))

theorem summation (u : Inside f) (v : Inside a) (w : Inside b) (m n q : N M)
    (e : ∀ j, j < q → f j + m*a j = n*b j) :
    sigma q f + m*sigma q a = n*sigma q b := by
  rw [←sum_lmul _ v,←sum_lmul _ w,←sum_add u (fnProd (inside_const _) v)]
  exact sigma_eq (add_in u (fnProd (inside_const _) v)) (fnProd (inside_const _) w) e

theorem diff_gap (a : Matrix F) (b : Matrix G) (n q : N M) :
    gapSum n q (diffRow n F) (diffRow n G) +
      n*gap q (meanSum n F) (meanSum n G) = (n*n)*rawGap n q F G := by
  have y : Matrix (fun i j => sqDist (diffRow n F i j) (diffRow n G i j)) :=
    sq_matrix (diff_matrix a _) (diff_matrix b _)
  have w : Matrix (fun i j => squareGap (F i j) (G i j)) :=
    fun i j => squareGapD (a i j) (b i j)
  have c : Matrix (fun j i => sqDist (diffRow n F i j) (diffRow n G i j)) := fun j i => y i j
  have d : Matrix (fun j i => squareGap (F i j) (G i j)) := fun j i => w i j
  have e := summation (c.total n) (squareGap_in (mean_in a n) (mean_in b n))
    (d.total n) n (n*n) q (fun j _ => delta_sum (col a j) (col b j) n)
  rw [interchange c q n,interchange d q n] at e
  exact e

theorem delta_sq (n x X : N M) :
    sqLen (delta n x X) + (2*n*X)*x = n*n*(x*x) + X*X := by
  simp only [delta,sqLen,lo_cp,hi_cp]
  have a := squareGap_eq (n*x) X
  grind only

theorem delta_mass (u : Inside f) (n : N M) :
    sigma n (fun i => sqLen (delta n (f i) (sigma n f))) +
      n*(sigma n f * sigma n f) = (n*n)*mass2 n f := by
  have e := congrArg (sigma n) (funext fun i => delta_sq n (f i) (sigma n f))
  have d : Inside (fun i => sqLen (delta n (f i) (sigma n f))) :=
    graph_exists (lenD ((FnV.fixed (delta_inside u n _)).call (Num.norm (V.root M))))
  rw [sum_add d (fnProd (inside_const _) u),sum_lmul _ u,
    sum_add (fnProd (inside_const _) (fnProd u u)) (inside_const _),sum_lmul _ (fnProd u u),sum_const] at e
  unfold mass2
  grind only

theorem diff_energy (a : Matrix F) (n q : N M) :
    energy n q (diffRow n F) + n*base2 n q F = (n*n)*raw n q F := by
  have c : Matrix (fun j i => sqLen (diffRow n F i j)) := fun j i => lenD (diff_matrix a _ i j)
  have d : Matrix (fun j i => F i j * F i j) := fun j i => timesD (a i j) (a i j)
  have e := summation (c.total n) (fnProd (mean_in a n) (mean_in a n))
    (d.total n) n (n*n) q (fun j _ => delta_mass (col a j) n)
  rw [interchange c q n,interchange d q n] at e
  exact e

end Edge.Rigid
