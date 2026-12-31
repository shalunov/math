import Directed.ConstantTail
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

theorem predictable (ad : AD M) (R₀ : Rows B k Φ D₀) (v : Diffuse k Φ)
    (a : TagD τ) (h : Inside f) (s : Predictor.Fits f k (signal Φ τ)) (p : 0 < k) :
    AE (fun x => ∀ i, i < k → Revealed Φ τ (predict f 1) 1 i x) := by
  obtain ⟨Y,w⟩ := (straightening ad R₀ a h s p).exists_mem
  have g : MapD Φ := fun x => R₀.field.graph x
  have t : FamilyD M (signal Φ τ) := signalD g a
  have q := diffuse_energy ad t h s (fun _ l => signal_diffuse v τ l)
  apply ((fits_eventually ad t h s).both ((constancy ad R₀ a h s w).both q)).mono
  rintro x ⟨⟨n,u⟩,z,y⟩ i l
  obtain ⟨j,_,b,c⟩ := z i l
  have d := c.resolve_right (fun m => y i l (soft_energy h b m))
  exact strong_tail h (fun _ e => u _ e i l) (hard_wins h b d)

/-- All diffuse representatives admit a simultaneous countable partition
into injective pieces. There is no effectiveness assumption on the
permutation matching the output degrees. -/
theorem numbered (ad : AD M) (R₀ : Rows B k Φ D₀) (v : Diffuse k Φ) (p : 0 < k) :
    Numbered k Φ := by
  have g : MapD Φ := fun x => R₀.field.graph x
  have a : TagD (M:=M) (fun _ _ => 0) := fun _ _ => Num.const _
  have w : FamilyD M (signal Φ (fun _ _ => 0)) := signalD g a
  have h := book_in w k
  apply revealed_numbered (τ:=fun _ _ => 0) g a (predictD h 1) one_pos
  exact predictable (τ:=fun _ _ => 0) ad R₀ v a h (fits_book ad w k) p

theorem diffuse_dominates (ad : AD M) (R₀ : Rows B k Φ D₀) (v : Diffuse k Φ) :
    AE (Dominates B k Φ) := by
  apply Classical.byContradiction
  intro e
  exact e (recover_input ad R₀ (numbered ad R₀ v (positive_width R₀ e)))

end Binary

end Directed
