import Directed.TaggedTransport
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
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}
variable {G₀ : Real M → Real M} {g₀ : Fn M} {U₀ : N M → N M → Real M → Prop}
variable {τ : N M → Real M → N M} {p₀ : N M → Real M → N M → N M}

/-- One conull set for all masks computable in the base, with the
actual unique matching of output labels. -/
theorem mask_variation (ad : AD M) (r : Labels.Rows B k F D) (u : TagD τ)
    (h : Inside f) (s : Fits f k (signal F τ)) :
    AE (fun x => D x ∧ ∀ c, TLe c B →
      let y := Inverse.toggle x c
      D y ∧ Coherent F k τ h x y ∧
      ∀ i, i < k → ∃ j, j < k ∧ degree (column (F x) i) = degree (column (F y) j) ∧
        (∀ m, m < k → degree (column (F x) i) = degree (column (F y) m) → m = j) ∧
        LimitedBill (actualTrack h i (signal F τ i x) x)
          (actualTrack h j (signal F τ j y) y)) := by
  have a : MapD F := fun x => r.field.graph x
  let C := fun i x => Coherent F k τ h x (Inverse.toggle x (Program.readout B i))
  have d : ChoiceDef M C := fun i x =>
    coherentD a u h k x (toggleD x (Program.readoutD (RV.const B) i))
  have o (i) : AE (C i) := tagged_transport ad (toggle_action (Program.readout B i)) a u h s
  apply ((concurrent ad r.region r.full B).both (all_fair ad d o)).mono
  rintro x ⟨⟨q,z⟩,t⟩
  refine ⟨q,fun c b => ?_⟩
  obtain ⟨j,w⟩ := Finite.compile b
  have e : Coherent F k τ h x (Inverse.toggle x c) := by
    simpa only [C,Program.readout_exact w] using t j
  refine ⟨z c b,e,fun i l => ?_⟩
  obtain ⟨k,a,p,v⟩ := r.matching q (z c b) (masked_equiv x b) l
  exact ⟨k,a,p,v,e _ _ l a p⟩

def AllMasks (B : Real M) (F : Real M → Real M) (k : N M) (τ : N M → Real M → N M)
    (h : Inside f) (x : Real M) :=
  ∀ c, TLe c B → Coherent F k τ h x (Inverse.toggle x c)

theorem concurrent_change (ad : AD M) (r : Labels.Rows B k F D) (u : TagD τ)
    (h : Inside f) (s : Fits f k (signal F τ)) :
    AE (AllMasks B F k τ h) :=
  (mask_variation ad r u h s).mono fun _ t c b => (t.2 c b).2.1

end Predictor

end Directed
