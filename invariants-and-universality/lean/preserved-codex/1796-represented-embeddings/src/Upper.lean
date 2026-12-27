import PositiveGroups
import BanachGroups

/-! Internal lists, cardinal upper bounds and minimality. -/

namespace FixedCardinal
open Cardinal Topology InvariantsUniversality.FamilyLeftCompletion
universe u

def Covers {B : Type (u+1)} (C : B → Prop) (R : B → B → Prop)
    {I : Type u} (H : I → B) : Prop :=
  (∀ i, C (H i)) ∧ ∀ G, C G → ∃ i, R (H i) G

def Upper {B : Type (u+1)} (C : B → Prop) (R : B → B → Prop) (μ : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (H : I → B), #I ≤ μ ∧ Covers C R H

def Exact {B : Type (u+1)} (C : B → Prop) (R : B → B → Prop) (μ : Cardinal.{u}) : Prop :=
  (∃ (I : Type u) (H : I → B), #I = μ ∧ Covers C R H) ∧
    ∀ (I : Type u) (H : I → B), Covers C R H → μ ≤ #I

theorem exact_of_upper_lower {B : Type (u+1)} {C : B → Prop} {R : B → B → Prop}
    {μ : Cardinal.{u}} (hu : Upper C R μ)
    (hl : ∀ (I : Type u) (H : I → B), Covers C R H → μ ≤ #I) :
    Exact C R μ := by
  obtain ⟨I,H,hi,h⟩ := hu
  exact ⟨⟨I,H,hi.antisymm (hl I H h),h⟩,hl⟩

theorem no_single {B : Type (u+1)} {C : B → Prop} {R : B → B → Prop}
    {μ : Cardinal.{u}} (he : Exact C R μ) (hμ : 1 < μ) :
    ¬ ∃ H, C H ∧ ∀ G, C G → R H G := by
  rintro ⟨H,hH,h⟩
  have hle := he.2 PUnit.{u+1} (fun _ => H)
    ⟨fun _ => hH, fun G hG => ⟨PUnit.unit,h G hG⟩⟩
  exact hμ.not_ge (by simpa using hle)

end FixedCardinal
