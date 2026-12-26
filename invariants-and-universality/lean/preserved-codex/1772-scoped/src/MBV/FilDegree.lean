import MBV.FilCodes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true

variable {W : Type u}

def degreePart (D : W → B) (b : Cardinal.{u}) : B :=
  upperDegree D (DeltaCount.Stage b) ⊓
    (⨆ a : Iio b, upperDegree D (DeltaCount.Stage a.val))ᶜ

theorem degreePart_least (D : W → B) (b : Cardinal.{u}) (a : Cardinal.{u}) (ha : a < b) :
    Disjoint (degreePart D b) (upperDegree D (DeltaCount.Stage a)) := by
  apply disjoint_iff_inf_le.mpr
  have h := le_iSup (fun t : Iio b => upperDegree D (DeltaCount.Stage t.val)) ⟨a,ha⟩
  exact (inf_le_inf inf_le_right h).trans_eq (compl_inf_self _)

theorem degreePart_cover {l : Levels ρ} {G : BooleanSimpleGraph B V}
    (cap : Capped l G) (x : V) :
    (⨆ d : DegCode ρ, degreePart (G.bit x) (degValue d)) = ⊤ := by
  let D := G.bit x
  let U := ⨆ d : DegCode ρ, degreePart D (degValue d)
  have step (b : Cardinal.{u}) (hb : b < ρ) : upperDegree D (DeltaCount.Stage b) ≤ U := by
    induction b using (wellFounded_lt : WellFounded ((· < ·) : Cardinal.{u} → Cardinal.{u} → Prop)).induction with
    | h b ih =>
      obtain ⟨d,hd⟩ := deg_hit hb
      let F := ⨆ a : Iio b, upperDegree D (DeltaCount.Stage a.val)
      have small : F ≤ U := iSup_le fun a => ih _ a.property (a.property.trans hb)
      have dom : degreePart D b ≤ U := by
        rw [← hd]
        exact le_iSup (fun t : DegCode ρ => degreePart D (degValue t)) d
      have eq : upperDegree D (DeltaCount.Stage b) =
          upperDegree D (DeltaCount.Stage b) ⊓ F ⊔ degreePart D b := by
        unfold degreePart F
        rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
      exact eq.trans_le (sup_le (inf_le_right.trans small) dom)
  apply top_unique
  apply le_of_positive_dense
  intro p _
  obtain ⟨q,hq,b,hb,f,hf,read⟩ := (capped_iff l G).mp cap x p
  let a : LocalList D (DeltaCount.Stage b) := ⟨condition q,f,hf,read⟩
  exact ⟨q,hq,(condition_le_iff _ _).mp
    ((le_iSup (fun s : LocalList D (DeltaCount.Stage b) => s.piece) a).trans (step b hb))⟩

theorem degreePart_disjoint (D : W → B) (i j : DegCode ρ) (ne : i ≠ j) :
    Disjoint (degreePart D (degValue i)) (degreePart D (degValue j)) := by
  rcases lt_or_gt_of_ne (deg_inj.ne ne) with h|h
  · exact ((degreePart_least D _ _ h).mono_right inf_le_left).symm
  exact (degreePart_least D _ _ h).mono_right inf_le_left

#print axioms degreePart_least
#print axioms degreePart_cover
#print axioms degreePart_disjoint
end MixedBV
end
