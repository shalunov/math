import Edge.Rigid.Disagree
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

theorem mat_scale (a : Matrix F) (b : Matrix G)
    (p : ∀ x y, x < n → y < n → k*F x y ≤ l*G x y) :
    k*totalMat n n F ≤ l*totalMat n n G := by
  unfold totalMat
  rw [←sum_lmul _ (a.total _),←sum_lmul _ (b.total _)]
  apply sigma_mono (fnProd (inside_const _) (a.total _)) (fnProd (inside_const _) (b.total _))
  intro x e
  rw [←sum_lmul _ (a.row _),←sum_lmul _ (b.row _)]
  exact sigma_mono (fnProd (inside_const _) (a.row _)) (fnProd (inside_const _) (b.row _))
    (fun _ t => p _ _ e t)

theorem mask_bound (a : Matrix H) (p : 0 < q) (u : Fits n m q H)
    (h : ∀ r, disagreement n (codeAt q m H r) ≤ t) :
    totalMat n n (unequal m H) ≤ 2*t := by
  have g : Matrix (fun x y => sigma (pow m) (fun r => masks q m H r x y)) := by
    intro Γ A X Y x y
    exact sigmaD (A:=A) (Num.const _) (F:=fun i r => masks q m H r (X i) (Y i))
      (masksD a q m (Num.norm (V.last _)) x.up y.up)
  have e : Matrix (fun r x => sigma n (fun y => masks q m H r y x)) := by
    intro Γ A R X p l
    exact sigmaD (A:=A) (Num.const _) (F:=fun i y => masks q m H (R i) y (X i))
      (masksD a q m p.up (Num.norm (V.last _)) l.up)
  have d : Inside (fun r => disagreement n (codeAt q m H r)) := e.total n
  apply cancel_factor (pow_pos m)
  have v := mat_scale (unequal_in a m) g (n:=n) (k:=pow m) (l:=2)
    (fun _ _ x y => collision_mask a p u x y)
  rw [masks_sum a] at v
  apply ll v
  have w := sigma_mono d (inside_const t) (n:=pow m) (fun r _ => h r)
  rw [sum_const] at w
  exact ll (Energy.left_mono 2 w) (.inl (by rw [mul_eq];grind only))

def Fault (T F G H : N M → N M → N M) (n m q : N M) (K : N M → N M → N M) :=
  ∀ x y, x < n → y < n → K x y = 0 →
    ∀ i, i < m → cyc q (H x i) (F y i) = G (T x y) i

theorem error_bounded {K : N M → N M → N M}
    (a : Matrix F) (b : Matrix G) (c : Matrix H) (p : 0 < q)
    (u : Fits n m q F) (v : Fits n m q H) (g : Fault T F G H n m q K)
    (s : N M) (l : x < n) (w : y < n) :
    errors q T (codeAt q m F s) (codeAt q m G s) (codeAt q m H s) x y ≤ K x y := by
  unfold errors miss
  split
  · exact zle _
  next h =>
    apply Sle.mpr
    exact (zle _).resolve_left fun e =>
      h (projection_add (c.row x) (a.row y) (b.row (T x y)) p (v x l) (u y w) (g x y l w e.symm) s)

end Edge.Rigid
