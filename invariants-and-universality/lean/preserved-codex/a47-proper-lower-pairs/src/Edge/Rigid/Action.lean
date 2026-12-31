import Edge.Rigid.Reindex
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
set_option maxHeartbeats 300000
set_option maxRecDepth 3000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid FirstJump.Internal.Estimates
open FirstJump.Transfer.Internal (plus_eq)
variable {op D₀ : N M → N M → N M}
variable {F G H J : N M → N M → N M}
open Directed.Tensor

theorem self_move (_u : Row n q op) (m : Matrix op) (a : Matrix F)
    (_l : e < n) (w : ∀ x, x < n → op e x = x) : cost n q op F F e 0 = 0 := by
  apply mat_agree a (moving m a _ _ _)
  intro i j v t
  rw [move,w _ v,cyc_comm,cyc_zero t]

theorem compose_cost (u : Row n q op) (m : Matrix op) (a : Matrix F) (b : Matrix G)
    (c : Matrix H) (h : x < n) (l : y < n) (w : i < q) (p : j < q) :
    cost n q op F H (op x y) (cyc q i j) ≤
    2*(cost n q op G H x i + cost n q op F G y j) := by
  have t := mat_tri a (moving m b q y j) (moving m (moving m c q x i) q y j) n q
  rw [combine u m a c h l w p,gap_move u.latin m b (moving m c _ _ _) l p,
    show ∀ k t : N M, k + t = t + k from comm] at t
  exact t

theorem back_cost (u : Row n q op) (m : Matrix op) (a : Matrix F) (b : Matrix G)
    (c : Matrix H) (h : x < n) (l : y < n) (w : i < q) (p : j < q) :
    cost n q op F G y j ≤
    2*(cost n q op G H x i + cost n q op F H (op x y) (cyc q i j)) := by
  have t := mat_tri a (moving m (moving m c q x i) q y j) (moving m b q y j) n q
  rw [combine u m a c h l w p,gap_move u.latin m (moving m c _ _ _) b l p,
    mat_sym n q (move op q x i H) G,show ∀ k t : N M, k + t = t + k from comm] at t
  exact t

theorem forward_cost (u : Row n q op) (m : Matrix op) (a : Matrix F) (b : Matrix G)
    (c : Matrix H) (h : x < n) (l : y < n) (w : i < q) (p : j < q) :
    cost n q op G H x i ≤
    2*(cost n q op F G y j + cost n q op F H (op x y) (cyc q i j)) := by
  have t := mat_tri (moving m b q y j) a (moving m (moving m c q x i) q y j) n q
  rw [combine u m a c h l w p,gap_move u.latin m b (moving m c _ _ _) l p,
    mat_sym n q (move op q y j G) F] at t
  exact t

theorem scale_pair (a : x ≤ 2*(y+z)) (n : N M) : n*x ≤ 2*(n*y+n*z) :=
  ll (Energy.left_mono n a) (.inl (by rw [mul_eq];grind only))

theorem action (u : Row n q op) (m : Matrix op) (a : Matrix F) :
    Gauge n q op (fun x i => n*cost n q op F F x i) := by
  refine ⟨fun x i => timesD (Num.const n) (costs m a a _ _ x i),?_,?_,?_⟩
  · intro e l w
    rw [self_move u m a l w]
    grind only
  · intro x y i j h l w p
    exact scale_pair (compose_cost u m a a a h l w p) _
  intro x y i j h l w p
  exact scale_pair (back_cost u m a a a h l w p) _

end Edge.Rigid
