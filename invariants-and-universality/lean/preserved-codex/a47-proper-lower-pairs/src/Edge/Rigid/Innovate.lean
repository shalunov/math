import Edge.Rigid.Conditional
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

def meanSum (n : N M) (F : N M → N M → N M) (j : N M) := sigma n (fun i => F i j)

def diffRow (n : N M) (F : N M → N M → N M) (i j : N M) :=
  cp (n*F i j) (meanSum n F j)

theorem meanD (a : Matrix F) (n : N M) (j : Num A p) :
    Num A (fun z => meanSum n F (p z)) := by
  unfold meanSum
  exact sigmaD (A:=A) (Num.const n) (F:=fun z i => F i (p z)) (a (Num.norm (V.last A)) j.up)

theorem diff_matrix (a : Matrix F) (n : N M) : Matrix (diffRow n F) :=
  fun i j => (timesD (Num.const n) (a i j)).cp (meanD a n j)

theorem col (a : Matrix F) (j : N M) : Inside (fun i => F i j) :=
  graph_exists (a (Num.norm (V.root M)) (Num.const j))

theorem diff_center (a : Matrix F) (n q : N M) : Center n q (diffRow n F) := by
  intro j _
  simp only [centered,diffRow,lo_cp,hi_cp]
  rw [sum_lmul n (col a j),sum_const]
  rfl

def delta (n x X : N M) := cp (n*x) X

theorem delta_eq (n x y X Y : N M) :
    sqDist (delta n x X) (delta n y Y) + (2*n*X)*x + (2*n*Y)*y =
      (n*n)*squareGap x y + squareGap X Y + (2*n*X)*y + (2*n*Y)*x := by
  have a := sq_eq (delta n x X) (delta n y Y)
  simp only [delta,lo_cp,hi_cp] at a ⊢
  have b := squareGap_eq x y
  have c := squareGap_eq X Y
  grind only

theorem delta_inside (a : Inside f) (n X : N M) : Inside (fun i => delta n (f i) X) :=
  graph_exists ((timesD (Num.const n) ((FnV.fixed a).call (Num.norm (V.root M)))).cp (Num.const X))

theorem sq_inside (u : Inside f) (v : Inside a) : Inside (fun i => sqDist (f i) (a i)) :=
  let x := Num.norm (V.root M)
  graph_exists (sqD ((FnV.fixed u).call x) ((FnV.fixed v).call x))

theorem delta_sum (u : Inside f) (v : Inside a) (n : N M) :
    let X := sigma n f
    let Y := sigma n a
    sigma n (fun i => sqDist (delta n (f i) X) (delta n (a i) Y)) +
      n*squareGap X Y = (n*n)*sigma n (fun i => squareGap (f i) (a i)) := by
  let X := sigma n f
  let Y := sigma n a
  have e := congrArg (sigma n) (funext fun i => delta_eq n (f i) (a i) X Y)
  have d := sq_inside (delta_inside u n X) (delta_inside v n Y)
  have g := squareGap_in u v
  have w := add_in (fnProd (inside_const (n*n)) g) (inside_const (squareGap X Y))
  rw [sum_add (add_in d (fnProd (inside_const _) u)) (fnProd (inside_const _) v),
    sum_add d (fnProd (inside_const _) u),sum_lmul _ u,sum_lmul _ v,
    sum_add (add_in w (fnProd (inside_const _) v)) (fnProd (inside_const _) u),
    sum_add w (fnProd (inside_const _) v),sum_add (fnProd (inside_const _) g) (inside_const _),
    sum_lmul _ g,sum_const,sum_lmul _ v,sum_lmul _ u] at e
  have t := squareGap_eq X Y
  dsimp only
  unfold X Y at e t
  grind only

end Edge.Rigid
