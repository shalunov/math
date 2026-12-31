import Edge.Rigid.Collision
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

variable {g h : Fn M}

def errors (q : N M) (T : N M → N M → N M) (f g h : Fn M) (x y : N M) :=
  miss (cyc q (h x) (f y)) (g (T x y))

theorem errors_in (m : Matrix T) (a : Inside f) (b : Inside g) (c : Inside h) (q : N M) :
    Matrix (errors q T f g h) :=
  fun x y => missD (cycD q ((FnV.fixed c).call x) ((FnV.fixed a).call y))
    ((FnV.fixed b).call (m x y))

theorem mat_bound (a : Matrix F) (b : Matrix G)
    (p : ∀ x y, x < n → y < n → F x y ≤ k*G x y) : totalMat n n F ≤ k*totalMat n n G := by
  unfold totalMat
  rw [← sum_lmul _ (b.total _)]
  apply sigma_mono (a.total _) (fnProd (inside_const _) (b.total _))
  intro x l
  rw [← sum_lmul _ (b.row _)]
  exact sigma_mono (a.row x) (fnProd (inside_const _) (b.row _)) fun _ t => p _ _ l t

theorem mismatch_bound (m : Matrix T) (s : Marginal n T) (a : Inside f) (b : Inside g)
    (c : Inside h) (u : ∀ x, x < n → f x < q) (v : ∀ x, x < n → g x < q)
    (w : ∀ x, x < n → h x < q) :
    bottom n q (tabulate f) (tabulate g) T h ≤ 2*totalMat n n (errors q T f g h) :=
  mat_bound (fee_matrix (tab_matrix a) (tab_matrix b) m c q) (errors_in m a b c _)
    (fun _ _ l p => dirac_gap (u _ p) (v _ (s.1 _ _ l p)) (w _ l))

theorem reduce_bias {D C S X Y : N M} (p : 0 < n) (a : S+D = n*n)
    (u : n*(n*n)+C*X ≤ C*(n*Y)+n*S) : D ≤ C*Y := by
  apply cancel_factor p
  have t := ll (leP _ _) u
  apply drop_add (a:=n*S)
  rw [plus_eq,plus_eq]
  apply ll _ (ll t _)
  · exact .inl (by grind only)
  exact .inl (by grind only)

theorem bias (m : Matrix T) (s : Marginal n T) (a : Inside f) (b : Inside g)
    (c : Inside h) (u : ∀ x, x < n → f x < q) (v : ∀ x, x < n → g x < q)
    (w : ∀ x, x < n → h x < q) (p : 0 < n)
    (r : Outcome n q (tabulate f) (tabulate g) T h) :
    disagreement n g ≤ factor q * (2*totalMat n n (errors q T f g h)) := by
  unfold Outcome at r
  rw [raw_hit b v] at r
  exact ll (reduce_bias p (collision b v) r)
    (Energy.left_mono _ (mismatch_bound m s a b c u v w))

end Edge.Rigid
