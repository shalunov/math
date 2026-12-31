import Directed.FrequencyCodes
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800

def chargeAt (p q r s ω : N M) :=
  let t := diff (p*s) (r*q)
  units (t*t*ω) ((q*s)*(q*s))

theorem chargeAtD {u v w : Γ → N M} (a : Num A p) (b : Num A q)
    (c : Num A u) (d : Num A v) (r : Num A w) :
    Num A (fun z => chargeAt (p z) (q z) (u z) (v z) (w z)) :=
  let n := diffD (timesD a d) (timesD c b)
  let y := timesD b d
  unitsD (timesD (timesD n n) r) (timesD y y)

theorem charge_spec (a b c d W : N M) (e : 0 < b) (v : 0 < d) :
    let n := diff (a*d) (c*b)
    let r := b*d
    chargeAt a b c d W * (r*r) ≤ n*n*W ∧ n*n*W < chargeAt a b c d W * (r*r) + r*r :=
  units_spec _ (mul_pos (mul_pos e v) (mul_pos e v))

theorem charge_tick (a b c d W : N M) :
    chargeAt a (a+b) c (c+d) W = tick a b c d W := by
  have z : diff (a*(c+d)) (c*(a+b)) = diff (a*d) (b*c) := by
    apply diff_unique
    rcases diff_spec (a*d) (b*c) with q|q
    · left; grind
    right; grind
  unfold chargeAt tick
  rw [z]

theorem charge_symm (a b c d W : N M) :
    chargeAt a b c d W = chargeAt c d a b W := by
  have z : diff (a*d) (c*b) = diff (c*b) (a*d) :=
    comm _ _
  unfold chargeAt
  rw [z,show b*d = d*b by grind]

theorem charge_close (p : 0 < a₂) (q : 0 < b₂) (v : 0 < ω)
    (x : closeCounts a₁ a₂ b₁ b₂ ω) : chargeAt a₁ a₂ b₁ b₂ ω ≤ 1 := by
  let t := diff (a₁*b₂) (b₁*a₂)
  have e : t ≤ a₂*b₂ := ll (Product.grow v _) (ll (Or.inl (times_comm _ _)) x)
  have y := (charge_spec a₁ a₂ b₁ b₂ ω p q).1
  have a := mul_pos p q
  apply dropR (mul_pos a a)
  apply ll y
  have r := products x e
  change ω*t * t ≤ _ at r
  apply ll _ (ll r _)
  · change t*t*ω = _ ∨ _
    exact Or.inl (by grind)
  exact Or.inl (by grind)

theorem charge_double (p : 0 < a₂) (q : 0 < b₂) (ω : N M) :
    2*chargeAt a₁ a₂ b₁ b₂ ω ≤ chargeAt a₁ a₂ b₁ b₂ (2*ω) := by
  have h := mul_pos p q
  have t := mul_pos h h
  have a := (charge_spec a₁ a₂ b₁ b₂ ω p q).1
  have b := (charge_spec a₁ a₂ b₁ b₂ (2*ω) p q).2
  apply (total _ _).resolve_right
  intro u
  have r := mul_rle (Sle.mpr u) ((a₂*b₂)*(a₂*b₂))
  rw [←MartinLR.Grid.mul_eq (S _),timesS,plus_eq,MartinLR.Grid.mul_eq] at r
  apply nlt (ll r (ll _ (ll (mul_lle 2 a) _))) b <;> exact Or.inl (by grind)

end Predictor

end Directed
