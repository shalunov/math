import Edge.Rigid.Pair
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
set_option maxHeartbeats 60000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor

def sqLen (x : N M) := squareGap (lo x) (hi x)

theorem lenD (u : Num A p) : Num A (fun z => sqLen (p z)) :=
  squareGapD u.lo u.hi

theorem expand (x y : N M) :
    sqDist x y + (2*lo x)*lo y + (2*hi x)*hi y =
    sqLen x + sqLen y + (2*lo x)*hi y + (2*hi x)*lo y := by
  have a := sq_eq x y
  have b := squareGap_eq (lo x) (hi x)
  have c := squareGap_eq (lo y) (hi y)
  unfold sqLen
  grind only

def centered (n : N M) (f : Fn M) := sigma n (fun i => lo (f i)) = sigma n (fun i => hi (f i))

theorem centered_price (d : Inside f) (g : centered n f) (x : N M) :
    n * sqLen x ≤ sigma n (fun i => sqDist x (f i)) := by
  let t := (FnV.fixed d).call (Num.norm (V.root M))
  have u : Inside (fun i => lo (f i)) := graph_exists t.lo
  have v : Inside (fun i => hi (f i)) := graph_exists t.hi
  have w : Inside (fun i => sqLen (f i)) := graph_exists (lenD t)
  have r : Inside (fun i => sqDist x (f i)) := graph_exists (sqD (Num.const x) t)
  have E := congrArg (sigma n) (funext fun i => expand x (f i))
  rw [sum_add (add_in r (fnProd (inside_const _) u)) (fnProd (inside_const _) v),
    sum_add r (fnProd (inside_const _) u),sum_lmul _ u,sum_lmul _ v,
    sum_add (add_in (add_in (inside_const _) w) (fnProd (inside_const _) v)) (fnProd (inside_const _) u),
    sum_add (add_in (inside_const _) w) (fnProd (inside_const _) v),
    sum_add (inside_const _) w,sum_lmul _ v,sum_lmul _ u,sum_const] at E
  unfold centered at g
  rw [g] at E
  apply ll (leP _ (sigma n fun i => sqLen (f i)))
  exact .inl (by rw [plus_eq];grind only)

theorem cancel_factor (l : 0 < n) (w : n*x ≤ n*y) : x ≤ y := by
  apply (total _ _).resolve_right
  intro p
  exact nlt w (by rw [←mul_eq,←mul_eq,times_comm,times_comm n x];exact product_strict p l)

def Center (n q : N M) (F : N M → N M → N M) :=
  ∀ j, j < q → centered n (fun i => F i j)

def energy (n q : N M) (F : N M → N M → N M) := totalMat n q fun i j => sqLen (F i j)

theorem avg_price (v : Matrix G) (n q : N M) (c : Center n q G) (x : N M) :
    n * sigma q (fun j => sqLen (G x j)) ≤
      sigma n (fun y => sigma q (fun j => sqDist (G x j) (G y j))) := by
  have d : Matrix (fun i j => sqDist (G x j) (G i j)) :=
    fun i j => sqD (v (Num.const _) j) (v i j)
  have z : Inside (fun j => sqLen (G x j)) :=
    graph_exists (lenD (v (Num.const _) (Num.norm (V.root M))))
  refine ll ?_ (.inl (interchange d n q).symm)
  rw [←sum_lmul _ z]
  exact sigma_mono (fnProd (inside_const n) z) (Matrix.total (f:=fun j i => sqDist (G x j) (G i j)) (fun j i => d i j) n)
    (fun j l => centered_price (f:=fun i => G i j) (Matrix.row (f:=fun j i => G i j) (fun j i => v i j) j) (c _ l) (G x j))

end Edge.Rigid
