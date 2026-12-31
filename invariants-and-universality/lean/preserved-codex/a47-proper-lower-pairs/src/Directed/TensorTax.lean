import Directed.PairVariance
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

theorem diff_in (F G : Weight C₀) :
    Inside (fun i => PrefixGap.diff (coord F i) (coord G i)) := by
  let i := Num.norm (V.root M)
  let j := Num.norm (V.last (base M))
  exact graph_exists (normD C₀ (f:=fun z => (coord F (asN M z)).val)
    (g:=fun z => (coord G (asN M z)).val) (pointwise_in F i.up j) (pointwise_in G i.up j))

def tax (n : N M) (F : Weight C₀) (g : List (Mirror M)) :=
  g.foldr (fun T a => change n F (pullW T F) + a) 0

theorem taxes_in (F : Weight C₀) (g : List (Mirror M)) :
    Inside (fun i => taxes (coord F i) g) := by
  induction g with
  | nil => exact inside_const 0
  | cons T g h => exact fnPlus (diff_in F (pullW T F)) h

theorem tax_sum (n : N M) (F : Weight C₀) (g : List (Mirror M)) :
    sigma n (fun i => taxes (coord F i) g) = tax n F g := by
  induction g with
  | nil => exact times_zero _
  | cons T g h =>
    change sigma n (fun i => PrefixGap.diff (coord F i) (coord (pullW T F) i) +
      taxes (coord F i) g) = change n F (pullW T F) + tax n F g
    rw [sum_add (diff_in _ _) (taxes_in F g),h,split_change]

theorem tax_cap (n : N M) (F : Weight C₀)
    (h : ∀ T ∈ system M, change n F (pullW T F) ≤ δ) :
    tax n F (system M) ≤ 8*δ := by
  have p (g : List (Mirror M)) (w : ∀ T ∈ g, change n F (pullW T F) ≤ δ) :
      tax n F g ≤ num g.length * δ := by
    induction g with
    | nil => exact Or.inl (times0 _).symm
    | cons T g a =>
      have t := a (fun U l => w U (List.mem_cons_of_mem _ l))
      change change n F (pullW T F) + tax n F g ≤ _
      rw [List.length_cons]
      change _ ≤ times (S (num g.length)) δ
      rw [timesS,comm]
      exact add_bound (w T (List.mem_cons_self ..)) t
  exact p _ h

end Tensor

end Directed
