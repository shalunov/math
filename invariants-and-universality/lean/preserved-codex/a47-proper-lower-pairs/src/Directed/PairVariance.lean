import Directed.ComponentGap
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

open Energy
variable {C₀ : Coins m}

def distances (f : Fn M) (n : N M) :=
  sigma n (fun i => sigma n (fun j => squareGap (f i) (f j)))

theorem distanceMatrix (u : Inside f) : Matrix (fun i j => squareGap (f i) (f j)) :=
  fun i j => squareGapD ((FnV.fixed u).call i) ((FnV.fixed u).call j)

theorem distances_eq (u : Inside f) (n : N M) :
    distances f n + 2*(sigma n f * sigma n f) = 2*n*sigma n (fun i => f i*f i) := by
  have h := Matrix.total (f:=fun i j => squareGap (f i) (f j)) (distanceMatrix u) n
  let a := sigma n f
  let b := sigma n (fun i => f i*f i)
  have p := fnProd (inside_const 2) (fnProd u (inside_const a))
  have q := fnPlus (fnProd (inside_const n) (fnProd u u)) (inside_const b)
  have e (i) (_ : i < n) : sigma n (fun j => squareGap (f i) (f j)) +
      2*(f i*a) = n*(f i*f i) + b := by
    have t := squareSum_eq (inside_const (f i)) u n
    rw [sum_const,sum_lmul _ u] at t
    exact (comm _ _).trans t
  have t := sigma_eq (fnPlus h p) q e
  rw [sum_add h p,sum_add (fnProd (inside_const n) (fnProd u u)) (inside_const b),
    sum_const,sum_lmul _ (fnProd u (inside_const a)),sum_rmul u,sum_lmul _ (fnProd u u)] at t
  unfold distances
  dsimp only [a,b] at t
  grind only

theorem scalar_gap (u : 0 < m) (F : Weight C₀) :
    distances (samples F) m ≤ 47*m*taxes F (system M) := by
  have h := uniform_gap F u
  have t : distances (samples F) m + 2*(mass C₀ F.val * mass C₀ F.val) =
      2*m*Weight.inner F F := distances_eq (samples_in F) _
  apply pad _ _ _ h
  grind only

theorem pointwise_in (F : Weight C₀) (v : Num A p) (i : Num A q) :
    Num A (fun z => samples (coord F (p z)) (q z)) :=
  (F.read (pointD C₀ i)).look v

theorem distances_in (F : Weight C₀) :
    Inside (fun i => distances (samples (coord F i)) m) :=
  let i := Num.norm (V.root M)
  let j := Num.norm (V.last (base M))
  let l := Num.norm (V.last (base M).up)
  graph_exists (sigmaD (F:=fun z j => sigma m
    (fun l => squareGap (samples (coord F (asN M z)) j) (samples (coord F (asN M z)) l)))
    (Num.const m) (sigmaD (A:=(base M).up) (F:=fun z l =>
      squareGap (samples (coord F (asN M z.1)) (asN M z.2)) (samples (coord F (asN M z.1)) l))
      (Num.const m) (squareGapD (pointwise_in F i.up.up j.up) (pointwise_in F i.up.up l))))

end Tensor

end Directed
