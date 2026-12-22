module
public import RelativePlaceRing14
public import ResidueCoordinates14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {K : Type} [Field K] [Algebra ℂ K] {n k m : ℕ} {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem placeUnit_of_inv (A : Rows k n) (Y : Finset (slowField q A)) (x : placeRing q A Y)
    (hn : x.val ≠ 0) (hm : x.val⁻¹ ∈ Y) : IsUnit x := by
  apply isUnit_iff_exists_inv.mpr
  exact ⟨⟨x.val⁻¹,placeExtra_mem A Y hm⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩

/-- Include finitely many comparison coefficients, the inverse localization
    denominator, and the torus units in the SAME finitely generated curve
    algebra. The localized map really lifts the fixed generic slab model. -/
theorem prepare_place_ring (A : Rows k n) (hq : Generic V q) (hc : ClosedG V)
    (Z : Finset (slowField q A)) (d : slowRing q A) (hd : d ≠ 0)
    (f : Localization.Away d →+* slowField q A)
    (comm : ∀ a : slowRing q A, f (algebraMap _ _ a) = algebraMap _ _ a) :
    ∃ Y : Finset (slowField q A), (∀ x∈Z, x∈placeRing q A Y) ∧
      (∀ j, IsUnit (placeSlow q A Y (.inr j))) ∧
      ∃ ψ : Localization.Away d →+* placeRing q A Y,
        ((placeRing q A Y).toSubring.subtype.comp ψ) = f := by
  classical
  let δ := algebraMap (slowRing q A) (slowField q A) d
  let y (j : Fin k) := (slowValue q A (.inr j))⁻¹
  let Y := insert δ⁻¹ (Z ∪ Finset.univ.image y)
  have hx (j : Fin k) : slowValue q A (.inr j) ≠ 0 := fun e =>
    genericMon_ne hq hc (A j) (congrArg Subtype.val e)
  have hd' : δ ≠ 0 := (IsFractionRing.injective (slowRing q A) (slowField q A)).ne (by simpa using hd)
  let g := placeBaseMap (q := q) A Y
  have unit : IsUnit (g d) := placeUnit_of_inv A Y _ hd' (Finset.mem_insert_self ..)
  let ψ := IsLocalization.Away.lift (S := Localization.Away d) d unit
  refine ⟨Y,fun x h => placeExtra_mem A Y (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)),
    fun j => placeUnit_of_inv A Y _ (hx j) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ j)))),ψ,?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  ext1 a
  change (placeRing q A Y).toSubring.subtype (ψ (algebraMap _ _ a)) = f (algebraMap _ _ a)
  rw [comm,show ψ (algebraMap _ _ a) = g a from IsLocalization.Away.lift_eq d unit a]
  rfl

theorem comp_laurent_map {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S)
    (g : S →+* T) (x : LaurentOver R m) :
    mapRingHom _ g (mapRingHom _ f x) = mapRingHom _ (g.comp f) x :=
  (DFunLike.congr_fun (mapRingHom_comp (M := RowZ m) g f) x).symm

end EAC.ResultI.Count.HP.Path.Relative
end
