import Edge.Rigid.Norm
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
set_option maxHeartbeats 180000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor

theorem cycD (q : N M) (a : Num A p) (b : Num A p') :
    Num A (fun z => cyc q (p z) (p' z)) :=
  Num.cond ((a.add b).lt (Num.const _)) (a.add b) ((a.add b).cut (Num.const q))

def move (op : N M → N M → N M) (q : N M) (x i : N M) (F : N M → N M → N M) :=
  fun y j => F (op x y) (cyc q i j)

theorem moving (m : Matrix op) (a : Matrix F) (q x i : N M) : Matrix (move op q x i F) :=
  fun u v => a (m (Num.const x) u) (cycD q (Num.const i) v)

theorem by_op (u : Latin n op) (m : Matrix op) (a : Inside f) (l : x < n) :
    sigma n (fun y => f (op x y)) = sigma n f := by
  have b (y) (w : y < n) := u.closed l w
  have c (y z) (p : y < n) (q : z < n) (t : op x y = op x z) :=
    (u.cancel l p l q (.inl rfl) t).2
  exact rearrange (m.row _) a b c (fun _ w => perm_onto (m.row _) b c w)

def totalMat (n q : N M) (F : N M → N M → N M) := sigma n fun i => sigma q (F i)

theorem mat_eq (a : Matrix F) (b : Matrix G)
    (h : ∀ i, i < n → ∀ j, j < q → F i j = G i j) : totalMat n q F = totalMat n q G :=
  sigma_eq (a.total _) (b.total _) (fun i l => sigma_eq (a.row i) (b.row i) (h i l))

theorem mat_move (u : Latin n op) (m : Matrix op) (a : Matrix F) (l : x < n) (w : i < q) :
    totalMat n q (move op q x i F) = totalMat n q F := by
  refine Eq.trans ?_ (by_op u m (a.total q) l)
  apply sigma_eq (Matrix.total (moving m a _ _ _) _) (fnComp (a.total _) (m.row _))
  exact fun y _ => by_op (cyc_latin q) (cycD q) (a.row (op x y)) w

theorem gap_move (u : Latin n op) (m : Matrix op) (a : Matrix F) (b : Matrix G)
    (l : x < n) (w : i < q) :
    gapSum n q (move op q x i F) (move op q x i G) = gapSum n q F G :=
  mat_move (F:=fun y j => sqDist (F y j) (G y j)) u m (sq_matrix a b) l w

theorem gap_eq_right (a : Matrix F) (b : Matrix G) (c : Matrix H)
    (h : ∀ i, i < n → ∀ j, j < q → G i j = H i j) :
    gapSum n q F G = gapSum n q F H :=
  mat_eq (sq_matrix a b) (sq_matrix a c) (fun i l j w => by rw [h i l j w])

def cost (n q : N M) (op F G : N M → N M → N M) (x i : N M) :=
  gapSum n q F (move op q x i G)

theorem costs (m : Matrix op) (a : Matrix F) (b : Matrix G) (n q : N M) :
    Matrix (cost n q op F G) := by
  intro Γ A X I h g
  let y := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  unfold cost gapSum move
  exact sigmaD (A:=A) (Num.const n) (F:=fun z y =>
    sigma q fun j => sqDist (F y j) (G (op (X z) y) (cyc q (I z) j)))
    (sigmaD (A:=A.up) (Num.const q) (F:=fun z j =>
      sqDist (F (asN M z.2) j) (G (op (X z.1) (asN M z.2)) (cyc q (I z.1) j)))
      (sqD (a y j) (b (m h.up.up y) (cycD q g.up.up j))))

theorem combine (u : Row n q op) (m : Matrix op) (a : Matrix F) (b : Matrix G)
    (h : x < n) (l : y < n) (w : i < q) (p : j < q) :
    gapSum n q F (move op q y j (move op q x i G)) = cost n q op F G (op x y) (cyc q i j) :=
  gap_eq_right a (moving m (moving m b _ _ _) _ _ _) (moving m b _ _ _)
    fun _ c _ d => by unfold move;rw [u.assoc h l c,cyc_assoc w p d]

end Edge.Rigid
