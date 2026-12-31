import Directed.TrimProfiles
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

theorem trim_table (ad : AD M) (h : Inside f) (Y : Real M) :
    AE (fun x => ∀ i t, LimitedBill (trial h i x) (trial h t Y) → Trim (trial h t Y)) := by
  apply all_fair ad
  · intro Γ A I X i x
    apply IU823FO.D.allN
    let t := Num.norm (V.last A)
    exact (Tensor.billD h i.up t x.up (RV.const _)).imp (trimD h Y t)
  intro i
  exact all_fair ad (fun t x => (Tensor.billD h (Num.const _) t x (RV.const _)).imp
    (trimD h Y t)) (fun t => trim_ae ad h i t Y)

theorem cost_profiles (ad : AD M) (h : Inside f) (w : Straight h k Y) :
    AE (fun x => ∀ i, i < k → ∃ t, t < k ∧ Trim (trial h t Y) ∧
      Comparable (trial h i x) (trial h t Y)) := by
  apply (w.2.both (trim_table ad h Y)).mono
  intro x u i l
  obtain ⟨t,a,b⟩ := u.1.2 i l
  exact ⟨t,a,u.2 i t b.2.2,b⟩

end Binary

end Directed
