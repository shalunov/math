import Directed.VectorSum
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


theorem gap_in (u : Inside a) (v : Inside b) (n : N M) :
    Inside (fun i => gap n (a i) (b i)) :=
  let j := Num.norm (V.root M)
  graph_exists (gapD (Num.const _) ((FnV.fixed u).call j) ((FnV.fixed v).call j))

theorem four_aux (x y z w r : N M) :
    2*r*(x*z+y*w)+2*(x*y)+r*r*(2*(z*w)) ≤
      2*r*(x*w+y*z)+(x*x+y*y)+r*r*(z*z+w*w) := by
  apply pad _ _ _ (young (x+r*w) (y+r*z))
  grind only

theorem four_sum (n x y z w r : N M) :
    2*r*(pair n x z+pair n y w)+2*pair n x y+r*r*(2*pair n z w) ≤
      2*r*(pair n x w+pair n y z)+(pair n x x+pair n y y)+r*r*(pair n z z+pair n w w) := by
  have p (a b : N M) := fnProd (row_in a) (row_in b)
  have g (a b c d : N M) := fnPlus (p a b) (p c d)
  have u (a b : N M) := fnProd (inside_const 2) (p a b)
  have h (a b c d t : N M) := fnProd (inside_const t) (g a b c d)
  have α := fnPlus (fnPlus (h x z y w (2*r)) (u x y)) (fnProd (inside_const (r*r)) (u z w))
  have β := fnPlus (fnPlus (h x w y z (2*r)) (g x x y y)) (h z z w w (r*r))
  have t := sigma_mono (n:=n) α β (fun _ _ => four_aux _ _ _ _ _)
  rw [sum_add (fnPlus (h x z y w (2*r)) (u x y)) (fnProd (inside_const (r*r)) (u z w)),
    sum_add (fnPlus (h x w y z (2*r)) (g x x y y)) (h z z w w (r*r)),
    sum_add (h x z y w _) (u x y),sum_add (h x w y z _) (g x x y y),sum_lmul _ (g x z y w),sum_lmul 2 (p x y),
    sum_lmul _ (u z w),sum_lmul 2 (p z w),sum_lmul _ (g x w y z),
    sum_lmul _ (g z z w w),sum_add (p x z) (p y w),sum_add (p x w) (p y z),
    sum_add (p x x) (p y y),sum_add (p z z) (p w w)] at t
  exact t

theorem four (n x y z w r : N M) :
    2*r*(pair n x z+pair n y w) ≤
      2*r*(pair n x w+pair n y z)+gap n x y+r*r*gap n z w := by
  have a := gap_eq n x y
  have b := gap_eq n z w
  apply pad _ _ _ (four_sum n x y z w r)
  grind only

end Tensor

end Directed
