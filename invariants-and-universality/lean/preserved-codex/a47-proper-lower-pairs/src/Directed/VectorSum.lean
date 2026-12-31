import Directed.ArraySwap
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 770000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}


theorem pair_in (u : Inside a) (v : Inside b) (n : N M) :
    Inside (fun i => pair n (a i) (b i)) :=
  let j := Num.norm (V.root M)
  graph_exists (pairD (Num.const _) ((FnV.fixed u).call j) ((FnV.fixed v).call j))

theorem pair_sum (v : Inside f) (k n x : N M) :
    pair n x (basket k n f) = sigma k (fun i => pair n x (f i)) := by
  let g := fun l j => atRow x l*atRow (f j) l
  have w : Matrix g := fun i j =>
    timesD ((Num.const x).look i) (((FnV.fixed v).call j).look i)
  refine Eq.trans ?_ (FirstJump.Internal.Estimates.interchange w n k)
  refine sigma_eq (fnProd (row_in _) (row_in _)) (Matrix.total w _) ?_
  intro i t
  rw [basket_row v k t]
  exact (sum_lmul _ (graph_exists (((FnV.fixed v).call (Num.norm (V.root M))).look
    (Num.const i)) : Inside (fun j => atRow (f j) i)) _).symm

theorem sum_pair (v : Inside f) (k n x : N M) :
    pair n (basket k n f) x = sigma k (fun i => pair n (f i) x) := by
  rw [pair_sym,pair_sum v]
  exact sigma_eq (pair_in (inside_const _) v _) (pair_in v (inside_const _) _) (fun _ _ => pair_sym _ _ _)

theorem basket_perm {π : Fn M} (v : Inside π) (u : Inside f) (n : N M)
    (l : ∀ i, i < k → π i < k)
    (h : ∀ i j, i < k → j < k → π i = π j → i = j)
    (s : ∀ j, j < k → ∃ i, i < k ∧ π i = j) :
    basket k n (fun i => f (π i)) = basket k n f := by
  unfold basket
  refine congrArg (IU823FO.tab n) (funext fun i => ?_)
  have z : Inside (fun j => atRow (f j) i) :=
    graph_exists (((FnV.fixed u).call (Num.norm (V.root M))).look (Num.const i))
  exact rearrange v z l h s

end Tensor

end Directed
