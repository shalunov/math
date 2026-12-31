import Directed.PairedTables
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
open PrefixGap
variable {g : Fn M}
variable {T₀ : N M → Real M → Real M}
open RR.Internal.Consumer Labels MaskRead

theorem twist_equiv (r : N M) (B X : Real M) :
    degree (join B X) = degree (join B (twist r X)) := by
  apply join_congr
  have t := twist_le r (twist r X)
  rw [twist_twice] at t
  exact (degree_eq _ _).mpr ⟨t,twist_le _ _⟩

theorem twist_match (ad : AD M) (R₀ : Rows B k Φ D₀) (a : TagD τ) (h : Inside f)
    (s : Predictor.Fits f k (signal Φ τ)) (r : N M) :
    AE (fun x => ∀ i, i < k → ∃ t, t < k ∧
      Together (trial (turn_in h r k) t x) (trial (turn_in h r k) t x) ∧
      LimitedBill (trial h i x) (trial (turn_in h r k) t x)) := by
  have m : MapD Φ := fun x => R₀.field.graph x
  have z := turn_fits h s r
  have u : FamilyD M (fun i x => signal Φ τ i (twist r x)) := fun i x => signalD m a i (twistD r x)
  have v := table_transport ad (signalD m a) u h (turn_in h r k) s z
  have w : AE (fun x => D₀ (twist r x)) := fun e => twist_thin r (R₀.full e)
  apply ((R₀.full.both w).both (v.both (smooth_ae ad u (turn_in h r k) z))).mono
  rintro x ⟨⟨d,e⟩,y,c⟩ i l
  obtain ⟨t,q,b⟩ := R₀.transfer x (twist r x) d e (twist_equiv r B x) i l
  exact ⟨t,q,c t q,y i t l q ((signal_degree _ _ _ _).trans (b.trans (signal_degree _ _ _ _).symm))⟩

theorem profile_stops (ad : AD M) (R₀ : Rows B k Φ D₀) (a : TagD τ) (h : Inside f)
    (s : Predictor.Fits f k (signal Φ τ)) (w : Straight h k Y) (r : N M) :
    AE (fun x => ∀ i, i < k → ∀ z, follows (trial h i x) (trial h z Y) →
      stops (trial h z Y) r) := by
  have v : AE (fun x => ∀ i, i < k → ∃ t, t < k ∧ follows
      (trial h i (twist r x)) (trial h t Y)) :=
    fun e => twist_thin r (realized_profiles ad h w e)
  apply ((twist_match ad R₀ a h s r).both (v.both (stops_all ad h Y r))).mono
  rintro x ⟨m,q,u⟩ i l z y
  obtain ⟨t,b,d,c⟩ := m i l
  obtain ⟨j,_,e⟩ := q t b
  have g := LimitedBill.trans (trial_live (turn_in h r k) t x) (trial_live h i x)
    (proper_active (code_proper _)) c.symm y.1
  have p := price_tail (trial_proper _ _ _) (code_proper _) d (code_smooth _) g
  exact u z j (predicts h b p e.2)

end Binary

end Directed
