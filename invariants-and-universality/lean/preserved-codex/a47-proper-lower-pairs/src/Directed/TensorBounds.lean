import Directed.TensorRows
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

def Cost (D a b s : N M) :=
  b ≤ a ∧ D*a ≤ D*b + 2*a*s

def Match (D a b s : N M) :=
  b*s + 2*D*b ≤ 2*D*a

theorem cost_init (D : N M) : Cost D 1 1 0 :=
  ⟨refl _,leP _ _⟩

theorem match_init (D : N M) : Match D 1 1 0 :=
  .inl (by grind only)

theorem cost_more (h : Cost δ a₁ b₁ s) (e : b₂ + γ = a₂) (t : δ*γ ≤ 2*a₂*n) :
    Cost δ (a₂*a₁) (b₂*b₁) (s+n) := by
  refine ⟨products (ll (leP _ _) (.inl e)) h.1,?_⟩
  have q := add_bound (mul_lle a₂ h.2) (mul_lle b₁ t)
  have y := mul_lle (2*a₂*n) h.1
  apply pad _ _ _ (add_bound q y)
  grind only

theorem match_more (h : Match δ a₁ b₁ s) (e : b₂ + γ = a₂) (t : a₂*n ≤ 2*δ*γ) :
    Match δ (a₂*a₁) (b₂*b₁) (s+n) := by
  unfold Match at h
  have q := add_bound (mul_lle a₂ h) (mul_lle b₁ t)
  have y := mul_rle (ll (leP b₂ γ) (.inl e)) (b₁*(s+n))
  unfold Match
  apply pad _ _ _ (add_bound q y)
  grind only

def similarity (d k : N M) (a b c f : Fn M) (n : N M) :=
  pair (pow n) (vec d k a b n) (vec d k c f n)

theorem sim_step (d k : N M) (a₀ : Inside a) (b₀ : Inside b) (c₀ : Inside c) (f₀ : Inside f)
    (i : N M) :
    similarity d k a b c f (S i) =
      kernel d k (a i) (b i) (c i) (f i) * similarity d k a b c f i := by
  unfold similarity vec
  rw [iter_succ _ (stem_step _ _ a₀ b₀),iter_succ _ (stem_step _ _ c₀ f₀),
    Energy.pow_next,plus_eq]
  exact branch_pair _ _ _ _ _ _ _

theorem sim_zero (d k : N M) (a₀ : Inside a) (b₀ : Inside b) (c₀ : Inside c) (f₀ : Inside f) :
    similarity d k a b c f 0 = 1 := by
  unfold similarity vec
  rw [iter_zero _ (stem_step _ _ a₀ b₀),iter_zero _ (stem_step _ _ c₀ f₀)]
  exact seed_pair _

end Tensor

end Directed
