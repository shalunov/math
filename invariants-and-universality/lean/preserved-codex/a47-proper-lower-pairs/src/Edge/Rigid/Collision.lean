import Edge.Rigid.Point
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
variable {T : N M → N M → N M} {u v : Fn M} {B R Z : Real M}
variable {P Q : N M}
variable {U V W : Γ → M.obj} {I₁ I₂ I₃ I₄ I₅ I₆ : Γ → N M}

def mismatchCount (n : N M) (f : Fn M) (z : N M) :=
  sigma n fun i => miss (f i) z

def disagreement (n : N M) (f : Fn M) := sigma n fun j => mismatchCount n f (f j)

theorem countD (a : Inside f) (n : N M) (z : Num A p) :
    Num A (fun j => mismatchCount n f (p j)) := by
  unfold mismatchCount
  exact sigmaD (A:=A) (Num.const n) (F:=fun t i => miss (f i) (p t))
    (missD ((FnV.fixed a).call (Num.norm (V.last _))) z.up)

theorem disagree_in (a : Inside f) (n : N M) : Inside (fun j => mismatchCount n f (f j)) :=
  graph_exists (countD a _ ((FnV.fixed a).call (Num.norm (V.root M))))

theorem match_split (a : Inside f) (n z : N M) :
    meanSum n (tabulate f) z + mismatchCount n f z = n := by
  let j := (FnV.fixed a).call (Num.norm (V.root M))
  have b : Inside (fun i => miss (f i) z) := graph_exists (missD j (Num.const z))
  have c : Inside (fun i => hit (f i) z) := graph_exists (hitD j (Num.const z))
  refine (sum_add c b n).symm.trans ?_
  simp only [split_hit,sum_const]
  exact times_one _

theorem match_weight (a : Inside f) (l : x < n) :
    sigma n (fun i => hit x i * f i) = f x := by
  have h : Inside (fun i => if x = i then f x else 0) :=
    graph_exists (Num.cond ((Num.const x).eq (Num.norm (V.root M))) (Num.const _) (Num.const _))
  apply Eq.trans (sigma_eq (fnProd (hit_in x) a) h _)
  · exact singleton_sum _ _ _ l
  intro i _
  unfold hit
  by_cases w : x = i
  · rw [ite_eq_left w,ite_eq_left w,w];grind only
  rw [ite_eq_right w,ite_eq_right w];grind only

theorem collision (a : Inside f) (p : ∀ i, i < n → f i < q) :
    base2 n q (tabulate f) + disagreement n f = n*n := by
  let w := meanSum n (tabulate f)
  have Z : Inside w := mean_in (tab_matrix a) n
  let M₀ := fun i j => hit (f i) j * w j
  have B : Matrix M₀ := fun i j =>
    timesD (hitD ((FnV.fixed a).call i) j) ((FnV.fixed Z).call j)
  have B' : Matrix (fun i j => M₀ j i) := fun i j => B j i
  have X : base2 n q (tabulate f) = sigma q (fun j => sigma n (fun i => M₀ i j)) := by
    apply sigma_eq (fnProd Z Z) (B'.total n)
    intro j _
    exact (sum_rmul (col (tab_matrix a) j) (w j) n).symm
  rw [X,←interchange B n q]
  unfold disagreement
  rw [←sum_add (B.total q) (disagree_in a n)]
  apply Eq.trans _ (sum_const n n)
  apply sigma_eq (add_in (B.total q) (disagree_in a n)) (inside_const _)
  intro i l
  have h : sigma q (M₀ i) = w (f i) := match_weight Z (p i l)
  rw [h]
  exact match_split a _ _

end Edge.Rigid
