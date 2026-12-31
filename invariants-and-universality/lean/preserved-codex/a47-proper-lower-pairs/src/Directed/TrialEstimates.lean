import Directed.SampleVector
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

def density (f : Fn M) (d j n : N M) := mag (key f d j) n
def energy (h : Inside f) (k d j n : N M) (X Y : Real M) :=
  gap (pow n) (roll h k d j n X) (roll h k d j n Y)

theorem density_pos (f : Fn M) (d j n : N M) : 0 < density f d j n :=
  mag_pos (fact_pos _) _

theorem energy_bound (h : Inside f) (p : 0 < k) (u : 0 < d) (j n : N M) (X Y : Real M) :
    energy h k d j n X Y ≤ k*k*(2*density f d j n) :=
  agg_cap (table_in h d j n X) (table_in h d j n Y) p
    (fun i _ => embed_self u (trial_good h u i X j n))
    (fun i _ => embed_self u (trial_good h u i Y j n))

theorem energy_close {π : Fn M} (h : Inside f) (p : 0 < k) (u : 0 < d) (v : Inside π)
    (l : ∀ i, i < k → π i < k)
    (g : ∀ i j, i < k → j < k → π i = π j → i = j)
    (s : ∀ j, j < k → ∃ i, i < k ∧ π i = j)
    (a : ∀ i, i < k → totalBill (trial h i X) (trial h (π i) Y) j j n ≤ r*pow n) :
    d*d*energy h k d j n X Y ≤ k*k*(4*density f d j n*(r+1)) :=
  matched_close (table_in h d j n X) (table_in h d j n Y) p v l g s
    (fun i t => embed_close u (trial_good h u i X j n) (trial_good h u (π i) Y j n)
      (a i t) (pow_index _) (pow_pos _))

theorem energy_far (h : Inside f) (l : i < k) (u : 0 < d)
    (a : ∀ t, t < k → 4*k*(d*d)*pow n ≤ totalBill (trial h i X) (trial h t Y) j j n) :
    density f d j n ≤ 4*energy h k d j n X Y := by
  have t : 0 < k := llt (zle i) l
  have z : pair (pow n) (tableVec h d j n X i) (tableVec h d j n X i) = density f d j n := embed_self u (trial_good h u i X j n)
  refine ll (.inl z.symm) (agg_far (n:=pow n) (table_in h d j n X) (table_in h d j n Y) t l ?_)
  intro l y
  exact ll (embed_far (r:=k) u (trial_good h u i X j n) (trial_good h u l Y j n)
    (a l y) (pow_pos _)) (.inl z.symm)

end Tensor

end Directed
