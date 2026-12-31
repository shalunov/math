import Directed.LabelChange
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
variable {T : N M → Real M → Real M}
variable {τ : N M → Real M → N M} {p₀ : N M → Real M → N M → N M}

variable {T₀ : N M → Real M → Real M} {σ : N M → Real M → N M}

theorem all_labels (ad : AD M) (a : FamilyD M T) (b : FamilyD M T₀)
    (h : Inside f) (g : Inside g₀) (s : Fits f k T) (t : Fits g₀ l T₀) :
    AE (fun x => ∀ i j, i < k → j < l → degree (T i x) = degree (T₀ j x) →
      LimitedBill (tableTrack h i (T i x) x) (tableTrack g j (T₀ j x) x)) := by
  let P := fun v x => lo v < k → hi v < l → degree (T (lo v) x) = degree (T₀ (hi v) x) →
    LimitedBill (tableTrack h (lo v) (T (lo v) x) x) (tableTrack g (hi v) (T₀ (hi v) x) x)
  have d : ChoiceDef M P := fun v x =>
    (v.lo.lt (Num.const k)).imp ((v.hi.lt (Num.const l)).imp
      (((V.degree (a v.lo x)).eq (V.degree (b v.hi x))).imp
        (tableBillD h g v.lo v.hi (a v.lo x) (b v.hi x) x)))
  have p (v) : AE (P v) := by
    by_cases z : lo v < k ∧ hi v < l
    · have r := degree_change ad (F:=T (lo v)) (G₀:=T₀ (hi v))
        (fun x => a (Num.const _) x) (fun x => b (Num.const _) x)
        (raw_row h s z.1) (raw_row g t z.2) (fun _ => leP _ _) (fun _ => leP _ _)
      exact r.mono fun _ u _ _ => u
    exact (random_ae (sample v)).mono fun _ _ c w => (z ⟨c,w⟩).elim
  apply (all_fair ad d p).mono
  intro x q i j
  simpa only [P,lo_cp,hi_cp] using q (cp i j)

/-- All labels and arbitrary attached numerical tags are compared
on one conull set. The constants are allowed to depend on the point
and on the matched labels. -/
theorem tagged_change (ad : AD M) (a : MapD F) (b : MapD G₀)
    (u : TagD τ) (v : TagD σ) (h : Inside f) (g : Inside g₀)
    (s : Fits f k (signal F τ)) (t : Fits g₀ l (signal G₀ σ)) :
    AE (fun x => ∀ i j, i < k → j < l → degree (column (F x) i) = degree (column (G₀ x) j) →
      LimitedBill (tableTrack h i (signal F τ i x) x) (tableTrack g j (signal G₀ σ j x) x)) := by
  apply (all_labels ad (signalD a u) (signalD b v) h g s t).mono
  intro x p i j c z e
  exact p i j c z ((signal_degree _ _ _ _).trans (e.trans (signal_degree _ _ _ _).symm))

end Predictor

end Directed
