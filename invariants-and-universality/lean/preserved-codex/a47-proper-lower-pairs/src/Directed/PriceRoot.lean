import Directed.PriceFork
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

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}

theorem stopped_sum (h : Inside f) (p : Proper P₁)
    (l : n ≤ span f j) (i v W b : N M) :
    size (protectedCell f j i n b W P₁ v) (span f j) * budget P₁ j W n ≤
      16 * mass f j i v * (b+W+2) := by
  let D := protectedCell f j i n b W P₁ v
  have d : Region M D := fun x => protectedD h _ _ _ _ _ _ (Num.const _) x
  have w (m : N M) : ∀ r X, plus r m = n → boundAt D f j i v n W b P₁ X r := by
    apply IU823FO.D.ind (r:=fun m => ∀ r X, plus r m = n → boundAt D f j i v n W b P₁ X r) _ _ _ m
    · apply IU823FO.D.allN
      apply allR
      let m := (Num.norm (V.root M)).up.up
      let r := (Num.norm (V.last (base M))).up
      let x := RV.view (V.last (base M).up)
      exact ((r.add m).eq (Num.const _)).imp (boundD h d j i v n W b P₁ x r)
    · intro r X t
      rw [p0] at t
      subst r
      exact fun a => add_bound (refl _) (mul_lle _ a)
    intro m ih r X t
    rw [ps,← sp] at t
    exact bound_fork h p (ll (leP _ _) (.inl t)) l v W b (fun Z _ => ih _ Z t)
  have u := w n 0 (blank M) (zp _)
  unfold boundAt spent budget overlap costNode at u
  rw [root,root,sigma0 (step_in h _ _ _ _ _ _),sigma0 (losses_in _ _ _)] at u
  unfold Predictor.mass budget
  apply pad _ _ _ (u (zle _))
  grind only

end Binary

end Directed
