import Edge.Rigid.Gauge
import Directed.ComponentGap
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
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor

/-- A signed integer is represented by its positive and negative summands. -/
def sqDist (x y : N M) := squareGap (lo x + hi y) (lo y + hi x)

theorem sq_eq (x y : N M) :
    2*((lo x+hi y)*(lo y+hi x)) + sqDist x y =
      (lo x+hi y)*(lo x+hi y)+(lo y+hi x)*(lo y+hi x) :=
  squareGap_eq _ _

theorem sq_refl (x : N M) : sqDist x x = 0 := by
  have t := sq_eq x x
  grind only

theorem sq_symm (x y : N M) : sqDist x y = sqDist y x := by
  have t := sq_eq x y
  have u := sq_eq y x
  grind only

theorem sq_tri (x y z : N M) : sqDist x z ≤ 2*(sqDist x y+sqDist y z) := by
  let w := squareGap (lo x+lo z+2*hi y) (hi x+hi z+2*lo y)
  have e : sqDist x z + w = 2*(sqDist x y+sqDist y z) := by
    have a := sq_eq x y
    have b := sq_eq y z
    have c := sq_eq x z
    have d := squareGap_eq (lo x+lo z+2*hi y) (hi x+hi z+2*lo y)
    unfold w
    grind only
  exact ll (leP _ _) (.inl e)

theorem sqD (u : Num A p) (v : Num A p') :
    Num A (fun z => sqDist (p z) (p' z)) :=
  squareGapD (u.lo.add v.hi) (v.lo.add u.hi)

def gapSum (n q : N M) (F G : N M → N M → N M) :=
  sigma n fun i => sigma q fun j => sqDist (F i j) (G i j)

theorem sq_matrix (u : Matrix F) (v : Matrix G) :
    Matrix (fun i j => sqDist (F i j) (G i j)) := fun i j => sqD (u i j) (v i j)

theorem add_in (u : Inside f) (v : Inside a) :
    Inside (fun i => f i + a i) :=
  let t := Num.norm (V.root M)
  graph_exists (((FnV.fixed u).call t).add ((FnV.fixed v).call t))

theorem sum_tri (u : Inside f) (v : Inside a) (w : Inside b)
    (h : ∀ i, i < n → f i ≤ 2*(a i+b i)) :
    sigma n f ≤ 2*(sigma n a+sigma n b) := by
  have d := sigma_mono u (fnProd (inside_const 2) (add_in v w)) h
  rwa [sum_lmul _ (add_in v w),sum_add v w] at d

theorem mat_tri (u : Matrix F) (v : Matrix G) (w : Matrix H) (n q : N M) :
    gapSum n q F H ≤ 2*(gapSum n q F G+gapSum n q G H) := by
  have a : Matrix (fun i j => sqDist (F i j) (H i j)) := sq_matrix u w
  have b : Matrix (fun i j => sqDist (F i j) (G i j)) := sq_matrix u v
  have c : Matrix (fun i j => sqDist (G i j) (H i j)) := sq_matrix v w
  apply sum_tri (a.total q) (b.total q) (c.total q)
  intro i _
  exact sum_tri (a.row i) (b.row i) (c.row i) (fun _ _ => sq_tri _ _ _)

theorem mat_sym (n q : N M) (F G : N M → N M → N M) :
    gapSum n q F G = gapSum n q G F := by
  unfold gapSum
  exact congrArg (sigma n) (funext fun i => congrArg (sigma q) (funext fun _ => sq_symm _ _))

theorem mat_agree (u : Matrix F) (v : Matrix G) (h : ∀ i j, i < n → j < q → F i j = G i j) :
    gapSum n q F G = 0 := by
  have w : Matrix (fun i j => sqDist (F i j) (G i j)) := sq_matrix u v
  apply Eq.trans (sigma_eq (w.total q) (inside_const 0) _)
  · rw [sum_const];exact (times_comm _ _).trans (times0 _)
  intro i a
  apply Eq.trans (sigma_eq (w.row i) (inside_const 0) _)
  · rw [sum_const];exact (times_comm _ _).trans (times0 _)
  intro j b
  rw [h _ _ a b,sq_refl]

end Edge.Rigid
