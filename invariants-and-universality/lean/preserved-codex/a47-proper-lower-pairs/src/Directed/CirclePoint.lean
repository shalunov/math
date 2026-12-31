import Directed.PredictorGap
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

def radius (d a b : N M) := d*d*(b*b)+a*a
def cosine (d a b : N M) := IU823FO.cut (d*d*(b*b)) (a*a)
def sine (d a b : N M) := 2*d*(a*b)

def Works (d k a b : N M) := 0 < b ∧ a ≤ b ∧ Divides (radius d a b) k

theorem radius_lower (a b d : N M) : d*d*(b*b) ≤ radius d a b := leP _ _

theorem cosine_le (u : 0 < d) (h : a₁ ≤ a₂) : a₁*a₁ ≤ d*d*(a₂*a₂) :=
  ll (products h h) (ll (Product.grow (mul_pos u u) _) (.inl (times_comm _ _)))

theorem cosine_eq (u : 0 < d) (h : a₁ ≤ a₂) :
    a₁*a₁ + cosine d a₁ a₂ = d*d*(a₂*a₂) := PrefixGap.sub_eq (cosine_le u h)

theorem radius_upper (u : 0 < d) (h : a₁ ≤ a₂) : radius d a₁ a₂ ≤ 2*(d*d*(a₂*a₂)) := by
  unfold radius
  apply pad _ _ _ (cosine_le u h)
  grind only

theorem radius_pos (u : 0 < d) (h : 0 < a₂) (a₁ : N M) : 0 < radius d a₁ a₂ :=
  tll (mul_pos (mul_pos u u) (mul_pos h h)) (radius_lower _ _ _)

def common (d n : N M) := fact (2*(d*d*(n*n)))

theorem works_common (u : 0 < d) (v : 0 < a₂) (h : a₁ ≤ a₂) (l : a₂ ≤ n) :
    Works d (common d n) a₁ a₂ :=
  ⟨v,h,divides_fact (radius_pos u v _)
    (ll (radius_upper u h) (mul_lle _ (mul_lle _ (products l l))))⟩

theorem exact_units (u : 0 < d) (v : Divides d n) : units n d*d = n := by
  have p := units_spec n u
  apply anti p.1
  obtain ⟨k,e⟩ := v
  have h : k ≤ units n d := by
    apply (total _ _).resolve_right
    intro t
    have z := mul_rle (Sle.mpr t) d
    rw [←mul_eq,←mul_eq,timesS,e] at z
    exact nlt z p.2
  exact ll (.inl e.symm) (mul_rle h _)

def slope (d k a b : N M) := units k (radius d a b)

theorem unit_eq (u : 0 < d) (a : Works d k a₁ a₂) :
    slope d k a₁ a₂*radius d a₁ a₂ = k := exact_units (radius_pos u a.1 _) a.2.2

def left (d k a b : N M) := slope d k a b*cosine d a b
def right (d k a b : N M) := slope d k a b*sine d a b
def kernel (d k a b c e : N M) :=
  left d k a b*left d k c e + right d k a b*right d k c e
def fee (d k a b c e : N M) :=
  slope d k a b*slope d k c e*(2*(d*d)*(diff (a*e) (c*b)*diff (a*e) (c*b)))

end Tensor

end Directed
