import Directed.PairCells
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

def apartEvent (n V : N M) (F : Weight C₀) (x : Real M) :=
  V ≤ 4*gap n (F.val (fstTape x)) (F.val (sndTape x))

theorem apartR (n V : N M) (F : Weight C₀) : Region M (apartEvent n V F) :=
  fun x => (Num.const _).le
    (timesD (Num.const _) (gapD (Num.const _) (F.read (fstD x)) (F.read (sndD x))))

theorem apartL (n V : N M) (F : Weight C₀) : Local (ev C₀.width) (apartEvent n V F) := by
  intro x y h
  unfold apartEvent
  rw [F.win _ _ (parts h).1,F.win _ _ (parts h).2]
  exact id

theorem apart_size (n V : N M) (F : Weight C₀) :
    V*size (apartEvent n V F) (ev C₀.width) ≤ 4*pairSum n F := by
  let P := fun i j => apartEvent n V F (join (point C₀ i) (point C₀ j))
  let R := fun i j => if P i j then 1 else (0 : N M)
  have d : Matrix R := fun i j =>
    Num.cond (apartR n V F ((pointD _ i).join (pointD _ j))) (Num.const _) (Num.const _)
  have w : Matrix (fun i j => gap n (samples F i) (samples F j)) := gap_matrix n F
  have q : area m m P = sigma m (fun i => sigma m (R i)) :=
    congrArg (sigma m) (funext (fun i => (tally_eq (P i) m).symm))
  apply ll (mul_lle V (area_bound C₀ (apartR _ _ _) (apartL _ _ _)))
  change V*area m m P ≤ _
  rw [q,←sum_lmul _ (Matrix.total d _),pairSum,
    ←sum_lmul _ (Matrix.total (f:=fun i j => gap n (samples F i) (samples F j)) w _)]
  refine sigma_mono (fnProd (inside_const _) (Matrix.total d _))
    (fnProd (inside_const _) (Matrix.total (f:=fun i j => gap n (samples F i) (samples F j)) w _)) ?_
  intro i _
  have v := Matrix.row (f:=fun i j => gap n (samples F i) (samples F j)) w i
  rw [←sum_lmul _ (Matrix.row d i),←sum_lmul _ v]
  refine sigma_mono (fnProd (inside_const _) (Matrix.row d i))
    (fnProd (inside_const _) v) ?_
  intro j _
  unfold R
  split
  · rename_i t
    simp only [P,apartEvent,fst_join,snd_join] at t
    rw [←mul_eq,times_one]
    exact t
  rw [←mul_eq,times_zero]
  exact zle _

end Tensor

end Directed
