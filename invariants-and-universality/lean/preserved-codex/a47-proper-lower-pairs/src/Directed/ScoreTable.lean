import Directed.ForkPrice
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

def Proper (P : Track M) := ∀ j n, 0 < P.den j n ∧ P.num j n ≤ P.den j n

theorem trial_proper (h : Inside f) (i : N M) (X : Real M) : Proper (trial h i X) :=
  fun _ n => ⟨wt_pos h _ _ _ _,overlap_mono h _ _ _ _ (le_of_lt (next n))⟩

theorem charge_cap (p : 0 < a₂) (q : 0 < b₂) (u : a₁ ≤ a₂) (v : b₁ ≤ b₂) (W : N M) :
    chargeAt a₁ a₂ b₁ b₂ W ≤ W := by
  have a := mul_rle u b₂
  have b := mul_rle v a₂
  have t : diff (a₁*b₂) (b₁*a₂) ≤ a₂*b₂ := by
    rcases diff_spec (a₁*b₂) (b₁*a₂) with e|e
    · exact ll (leQ _ _) (ll (.inl e.symm) a)
    exact ll (leQ _ _) (ll (.inl e.symm) (ll b (.inl (times_comm _ _))))
  have z := mul_pos p q
  apply dropR (mul_pos z z)
  exact ll (charge_spec _ _ _ _ W p q).1 (ll (mul_rle (products t t) W) (.inl (times_comm _ _)))

variable {a₀ b₀ c₀ : Γ → N M}

theorem targetD (u : Num A p) (v : Num A q) (w : Num A a₀) :
    Num A (fun z => target (p z) (q z) (a₀ z)) :=
  Num.cond ((chargeAtD u v (Num.const 1) (Num.const 1) w).le
    (chargeAtD u v (Num.const 1) (Num.const 2) w)) (Num.const _) (Num.const _)

theorem scoreD (u : Num A p) (v : Num A q) (w : Num A a₀) :
    Num A (fun z => score (p z) (q z) (a₀ z)) :=
  chargeAtD u v (Num.const 1) (targetD u v w) w

def losses (P : Track M) (j W i : N M) := score (P.num j i) (P.den j i) W
def budget (P : Track M) (j W m : N M) := sigma m (losses P j W)

theorem losses_in (P : Track M) (j W : N M) : Inside (losses P j W) :=
  let n := Num.norm (V.root M)
  graph_exists (scoreD (P.numD (Num.const j) n) (P.denD (Num.const j) n) (Num.const _))

theorem budgetD (P : Track M) (j : Num A p) (w : Num A q) (n : Num A a₀) :
    Num A (fun z => budget P (p z) (q z) (a₀ z)) :=
  let i := Num.norm (V.last A)
  sigmaD (F:=fun z => losses P (p z) (q z)) n
    (scoreD (P.numD j.up i) (P.denD j.up i) w.up)

theorem budget_s (P : Track M) (j W m : N M) :
    budget P j W (S m) = budget P j W m + score (P.num j m) (P.den j m) W :=
  sigmaS (losses_in P j W) m

end Binary

end Directed
