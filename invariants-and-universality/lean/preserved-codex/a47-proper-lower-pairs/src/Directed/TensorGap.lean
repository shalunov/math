import Directed.TensorTax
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

def pairSum (n : N M) (F : Weight C₀) :=
  sigma m (fun i => sigma m (fun j => gap n (samples F i) (samples F j)))

theorem gap_matrix (n : N M) (F : Weight C₀) :
    Matrix (fun i j => gap n (samples F i) (samples F j)) :=
  fun i j => gapD (Num.const _) (F.read (pointD _ i)) (F.read (pointD _ j))

theorem pair_sum_eq (n : N M) (F : Weight C₀) :
    pairSum n F = sigma n (fun l => distances (samples (coord F l)) m) := by
  let g := fun i j l => squareGap (samples (coord F l) i) (samples (coord F l) j)
  have v (i) : Matrix (g i) :=
    fun j l => squareGapD (pointwise_in F l (Num.const i)) (pointwise_in F l j)
  have w : Matrix (fun i l => sigma m (fun j => g i j l)) := by
    intro Γ A I L i l
    let j := Num.norm (V.last A)
    exact sigmaD (F:=fun z j => g (I z) j (L z)) (Num.const m)
      (squareGapD (pointwise_in F l.up i.up) (pointwise_in F l.up j))
  have z (i) :
      sigma m (fun j => gap n (samples F i) (samples F j)) =
      sigma n (fun l => sigma m (fun j => g i j l)) := by
    simp only [expand_gap]
    exact FirstJump.Internal.Estimates.interchange (v i) m n
  unfold pairSum
  simp only [z]
  exact FirstJump.Internal.Estimates.interchange w m n

theorem tensor_gap (n : N M) (u : 0 < m) (F : Weight C₀) :
    pairSum n F ≤ 47*m*tax n F (system M) := by
  rw [pair_sum_eq,←tax_sum,←sum_lmul _ (taxes_in F (system M))]
  exact sigma_mono (distances_in F) (fnProd (inside_const _) (taxes_in F _))
    (fun _ _ => scalar_gap u _)

theorem tensor_cap (n : N M) (u : 0 < m) (F : Weight C₀)
    (h : ∀ T ∈ system M, change n F (pullW T F) ≤ δ) :
    pairSum n F ≤ 376*m*δ := by
  have t := ll (tensor_gap n u F) (mul_lle _ (tax_cap n F h))
  exact ll t (.inl (by grind only))

end Tensor

end Directed
