import Directed.PairThreshold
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

def over (F G : Weight C₀) (n Z b : N M) (X : Real M) :=
  Z < pow b * gap n (F.val X) (G.val X)

theorem overR (F G : Weight C₀) (n Z b : N M) : Region M (over F G n Z b) :=
  fun x => (Num.const _).lt
    (timesD (Num.const _) (gapD (Num.const _) (F.read x) (G.read x)))

theorem overL (F G : Weight C₀) (n Z b : N M) : Local C₀.width (over F G n Z b) := by
  intro x y h
  unfold over
  rw [F.win _ _ h,G.win _ _ h]
  exact id

theorem charge_ind (F G : Weight C₀) (n Z b : N M)
    (h : ∀ X, gap n (F.val X) (G.val X) ≤ Z) (X : Real M) :
    pow b*gap n (F.val X) (G.val X) ≤ Z+(pow b*Z)*ind (over F G n Z b) X := by
  unfold ind
  split
  · rw [←mul_eq _ 1,times_one]
    exact ll (mul_lle _ (h _)) (leQ _ _)
  rename_i w
  exact ll ((total _ _).resolve_right w) (leP _ _)

theorem thin_charge {C : Coins (pow m)} (v : C.width = m)
    (F G : Weight C) (n Z b : N M) (h : ∀ X, gap n (F.val X) (G.val X) ≤ Z)
    (u : Thin (over F G n Z b) b) : pow b*Tensor.change n F G ≤ 2*pow m*Z := by
  let E := over F G n Z b
  have a : Region M E := overR _ _ _ _ _
  have l : Local C.width E := overL _ _ _ _ _
  have s := measured_in C (F:=ind E) (indM a)
  have w := gap_in (samples_in F) (samples_in G) n
  have t := sigma_mono (n:=pow m) (fnProd (inside_const (pow b)) w)
    (fnPlus (inside_const Z) (fnProd (inside_const (pow b*Z)) s))
    (fun i _ => charge_ind F G n Z b h (point C i))
  rw [sum_lmul _ w,sum_add (inside_const _) (fnProd (inside_const _) s),
    sum_const,sum_lmul _ s] at t
  change pow b*Tensor.change n F G ≤ pow m*Z+pow b*Z*Energy.mass C (ind E) at t
  rw [ind_mass C a l] at t
  have q := clopen_price a l u
  rw [←power_left,v,mul_eq] at q
  rw [v] at t
  apply pad _ _ _ (add_bound t (mul_rle q Z))
  grind only

end Tensor

end Directed
