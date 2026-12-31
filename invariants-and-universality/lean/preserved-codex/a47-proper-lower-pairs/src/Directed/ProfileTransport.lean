import Directed.Straightening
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
variable {T₁ T₂ : Mirror M} {S₀ : N M → Real M → Real M}

theorem profile_eq (h : Inside f) (k : N M) (Y : Real M)
    (a : Comparable (trial h i X) (trial h t Z)) :
    profile h k Y i X = profile h k Y t Z := by
  apply congrArg minim
  funext j
  apply propext
  constructor
  · rintro ⟨l,u⟩
    exact ⟨l, (a.symm.trans (R:=trial h j Y) ⟨a.1,trial_live h j Y,u⟩).2.2⟩
  rintro ⟨l,u⟩
  exact ⟨l,(a.trans (R:=trial h j Y) ⟨a.2.1,trial_live h j Y,u⟩).2.2⟩

theorem correct_region (a : FamilyD M S₀) (h : Inside f) (k : N M) :
    Region M (Correct f k S₀) := by
  intro Γ A X x
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let l := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  apply IU823FO.D.imp (l.le j)
  apply IU823FO.D.allN
  let i := Num.norm (V.last A.up.up)
  let v := x.up.up.up
  exact (i.lt (Num.const _)).imp ((viewD h j.up i v).eq (cylD (a i v) j.up))

def SameProfiles (B : Real M) (k : N M) (Φ : Real M → Real M) (τ : N M → Real M → N M)
    (x : Real M) :=
  ∀ c, TLe c B → ∀ i t, i < k → t < k →
    degree (Consumer.column (Φ x) i) =
      degree (Consumer.column (Φ (Inverse.toggle x c)) t) →
      τ i x = τ t (Inverse.toggle x c)

theorem mask_profiles (ad : AD M) (R₀ : Labels.Rows B k Φ D₀)
    (u : TagD τ) (h : Inside f) (s : Predictor.Fits f k (Predictor.signal Φ τ))
    (Y : Real M) :
    AE (SameProfiles B k Φ (profile h k Y)) := by
  have a : MapD Φ := fun x => R₀.field.graph x
  have b := Labels.concurrent ad (correct_region (signalD a u) h k)
    (fits_eventually ad (signalD a u) h s) B
  apply (b.both (concurrent_change ad R₀ u h s)).mono
  rintro x ⟨⟨p,t⟩,z⟩ c w i j l r e
  apply profile_eq
  exact ⟨trial_live h _ _,trial_live h _ _,trial_change h p (t c w) l r (z c w i j l r e)⟩

end Tensor

end Directed
