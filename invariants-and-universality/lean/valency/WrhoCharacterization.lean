module
public import WrhoCLower
public import WrhoRayFamilyLower

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

theorem wrho_upper_lower_predicate_agrees {V : Type u} (G : SimpleGraph V) :
    UpperWrhoExceptional G = WrhoExceptionalComponents G := rfl

theorem wrho_cover_E_lower {κ ρ q : Cardinal.{u}} (hω : ℵ₀ ≤ κ) (hρ : ρ ≤ κ)
    (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀)
    (h : WrhoArbitraryCover κ ρ q) :
    wrhoRealCoverNumber Z ρ κ ≤ q := by
  have hRay : GlobalSubsetCover BinaryRayCode.{u} ρ κ q :=
    wrho_induced_cover_implies_E hω hρ h
  let e : BinaryRayCode.{u} ≃ Z := Classical.choice
    (Cardinal.eq.mp (mk_binaryRayCode.trans hZ.symm))
  have hGlobal : GlobalSubsetCover Z ρ κ q := by
    refine cofinalAt_of_coding (S := fun (s : SmallSubset BinaryRayCode.{u} ρ)
      (t : SmallSubset BinaryRayCode.{u} κ) => s.val ⊆ t.val)
      (smallImage e.symm) (smallImage e) ?_ q hRay
    intro s t hh z hz
    exact ⟨e.symm z,hh ⟨z,hz,rfl⟩,e.apply_symm_apply z⟩
  exact csInf_le' (show q ∈ ({r | GlobalSubsetCover Z ρ κ r} : Set Cardinal.{u}) from hGlobal)

abbrev WrhoAlephOmega : Cardinal.{u} := ℵ_ (Ordinal.omega0 : Ordinal.{u})

def WrhoInternalCover (κ ρ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : WrhoGuestCode κ ρ) (H : WrhoCappedCode κ) =>
    ∃ f : G.val.graph ↪g H.val.graph, PreservesValency G.val.graph H.val.graph f) q

theorem wrhoInternalCover_to_arbitrary {κ ρ q : Cardinal.{u}} :
    WrhoInternalCover κ ρ q → WrhoArbitraryCover κ ρ q := by
  rintro ⟨F,hF,hCov⟩
  refine ⟨Subtype.val '' F,Cardinal.mk_image_le.trans hF,fun G => ?_⟩
  obtain ⟨H,hH,h⟩ := hCov G
  exact ⟨H.val,⟨H,hH,rfl⟩,h⟩

/-- Edition VII, Theorem uni:val:C, the exact Wρ clause.
The same least budget is forced even for arbitrary size-κ hosts,
whereas the produced hosts keep the strict ambient valency cap. -/
theorem wrho_aleph_omega_characterization (ρ q : Cardinal.{u})
    (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀)
    (hρ : ρ ≤ WrhoAlephOmega.{u}) :
    let m := max (ordinaryWrhoTailMinimum WrhoAlephOmega.{u})
      (wrhoRealCoverNumber Z ρ WrhoAlephOmega.{u})
    (WrhoInternalCover WrhoAlephOmega.{u} ρ q ↔ m ≤ q) ∧
    (WrhoArbitraryCover WrhoAlephOmega.{u} ρ q ↔ m ≤ q) := by
  intro m
  have hLower : WrhoArbitraryCover WrhoAlephOmega.{u} ρ q → m ≤ q := fun h =>
    max_le (wrho_aleph_omega_C_lower ρ q h)
      (wrho_cover_E_lower Cardinal.isSingular_aleph_omega0.aleph0_le hρ Z hZ h)
  have hUpper : m ≤ q → WrhoInternalCover WrhoAlephOmega.{u} ρ q := by
    intro hq
    obtain ⟨F,hF,hCov⟩ := wrho_aleph_omega_internal_cover ρ Z hZ hρ
    exact ⟨F,hF.trans hq,hCov⟩
  exact ⟨⟨fun h => hLower (wrhoInternalCover_to_arbitrary h),hUpper⟩,
    ⟨hLower,fun h => wrhoInternalCover_to_arbitrary (hUpper h)⟩⟩

#print axioms wrho_upper_lower_predicate_agrees
#print axioms wrho_cover_E_lower
#print axioms wrho_aleph_omega_characterization
end
end IU.ValencyUpper
