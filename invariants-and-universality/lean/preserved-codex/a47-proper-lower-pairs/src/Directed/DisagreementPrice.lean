import Directed.EdgeThreshold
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
open RR.Internal.Reading
variable {D₀ : Real M → Prop} {Φ : Real M → Real M} {τ : N M → Real M → N M}

theorem scaled_tax (n : N M) (F : Weight C₀)
    (h : ∀ T ∈ system M, γ*Tensor.change n F (pullW T F) ≤ δ) :
    γ*tax n F (system M) ≤ 8*δ := by
  have p (g : List (Mirror M)) (w : ∀ T ∈ g, γ*Tensor.change n F (pullW T F) ≤ δ) :
      γ*tax n F g ≤ num g.length * δ := by
    induction g with
    | nil =>
      change γ*0 ≤ 0*δ
      exact .inl (by grind only)
    | cons T g a =>
      have t := a (fun U l => w U (List.mem_cons_of_mem _ l))
      change γ*(Tensor.change n F (pullW T F) + tax n F g) ≤ _
      rw [List.length_cons]
      change _ ≤ times (S (num g.length)) δ
      rw [timesS,comm,plus_eq,mul_eq]
      apply pad _ _ _ (add_bound (w T (List.mem_cons_self ..)) t)
      grind only
  exact p _ h

def exponent (q k : N M) := 4*47*8*2*2*(k*k)*pow q

theorem price {C : Coins (pow m)} (v : C.width = m)
    (F : Weight C) (n : N M) (u : 0 < δ) (q : N M) (p : 0 < k)
    (a : ∀ X Y, gap n (F.val X) (F.val Y) ≤ k*k*(2*δ))
    (h : ∀ T ∈ system M, Thin (over F (pullW T F) n (k*k*(2*δ)) (exponent q k))
      (exponent q k)) :
    Thin (apartEvent n δ F) q := by
  let b := exponent q k
  have z := scaled_tax n F (γ:=pow b) (δ:=2*pow m*(k*k*(2*δ))) (fun T p =>
    thin_charge v F (pullW T F) _ _ _ (fun X => a _ _) (h T p))
  have s := mul_lle (pow b*4) (tensor_gap n (pow_pos _) F)
  have t := mul_lle (pow b) (apart_size n δ F)
  have r := mul_lle (4*47*pow m) z
  have g := mul_lle (δ*size (apartEvent n δ F) (ev C.width)) (pow_index b)
  apply clopen_thin (apartR n δ F) (apartL n δ F)
  have l : 0 < 4*47*8*2*2*(k*k)*δ := by
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (ltS.mpr (zle _)) (ltS.mpr (zle _))) (ltS.mpr (zle _))) (two_pos _)) (two_pos _))
        (mul_pos ‹0 < k› ‹0 < k›)) u
  apply dropL l
  rw [←power_left,mul_eq]
  have y : pow (ev C.width) = pow m*pow m := by rw [v];exact (Energy.pow_mul _ _).symm
  rw [y]
  apply pad _ _ _ (add_bound g (add_bound t (add_bound s r)))
  dsimp only [b,exponent]
  grind only

end Tensor

end Directed
