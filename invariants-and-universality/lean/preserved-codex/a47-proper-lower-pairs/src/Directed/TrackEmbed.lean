import Directed.TensorIteration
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix interchange singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

def embed (d k : N M) (P : Track M) (j n : N M) := vec d k (P.num j) (P.den j) n
def mag (k n : N M) := Lottery.volume (k*k) n
def Good (d k : N M) (P : Track M) (j n : N M) := Valid d k (P.num j) (P.den j) n

theorem embed_self (u : 0 < d) (v : Good d k P₁ j n) :
    pair (pow n) (embed d k P₁ j n) (embed d k P₁ j n) = mag k n :=
  sim_self u (Matrix.row P₁.numD j) (Matrix.row P₁.denD j) v

theorem embed_cos (u : 0 < d) (v : Good d k P₁ j n) (t : Good d k P₂ j n) :
    let e := pair (pow n) (embed d k P₁ j n) (embed d k P₂ j n)
    Cost (d*d*pow n) (mag k n) e (totalBill P₁ P₂ j j n+n) ∧
    Match (d*d*pow n) (mag k n) e (totalBill P₁ P₂ j j n) :=
  iterated u (Matrix.row P₁.numD j) (Matrix.row P₁.denD j)
    (Matrix.row P₂.numD j) (Matrix.row P₂.denD j) v t (pow n)

def gap (n X Y : N M) := IU823FO.cut (pair n X X + pair n Y Y) (2*pair n X Y)

theorem pair_sym (n x y : N M) : pair n x y = pair n y x :=
  sigma_eq (fnProd (row_in _) (row_in _)) (fnProd (row_in _) (row_in _))
    (fun _ _ => times_comm _ _)

theorem pair_le (n x y : N M) : 2*pair n x y ≤ pair n x x + pair n y y := by
  unfold pair
  rw [←sum_lmul _ (fnProd (row_in _) (row_in _)),←sum_add (fnProd (row_in _) (row_in _))
    (fnProd (row_in _) (row_in _))]
  refine sigma_mono (fnProd (inside_const _) (fnProd (row_in _) (row_in _)))
    (fnPlus (fnProd (row_in _) (row_in _)) (fnProd (row_in _) (row_in _))) ?_
  intro i _
  have t := young (atRow x i) (atRow y i)
  apply pad _ _ _ t
  grind only

theorem gap_eq (n x y : N M) :
    2*pair n x y + gap n x y = pair n x x + pair n y y := sub_eq (pair_le n x y)

theorem gapD {r : Γ → N M} (n : Num A r) (a : Num A p) (b : Num A q) :
    Num A (fun z => gap (r z) (p z) (q z)) :=
  ((pairD n a a).add (pairD n b b)).cut (timesD (Num.const 2) (pairD n a b))

end Tensor

end Directed
