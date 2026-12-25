import Local
import Mathlib.Topology.Baire.BaireMeasurable

/-! Checking the ambient formulations of relative category in Local. -/

open Set Filter
namespace LS

variable {J : Type} {Y : Type*} {f : X J → Y}
variable {U S : Set (X J)} {j : J} {m : ℕ}

theorem meagre_on_iff (hu : IsOpen U) :
    IsMeagre (U ∩ S) ↔ IsMeagre ((Subtype.val : U → X J) ⁻¹' S) := by
  constructor
  · intro h
    apply (h.preimage_of_isOpenMap continuous_subtype_val hu.isOpenMap_subtype_val).mono
    exact fun x hx => ⟨x.property, hx⟩
  · intro h
    apply h.image_val.mono
    exact fun x hx => ⟨⟨x,hx.1⟩, hx.2, rfl⟩

theorem Flat_iff_residual :
    Flat f j m U ↔ IsOpen U ∧ U.Nonempty ∧
      ∀ n > m, (Subtype.val : U → X J) ⁻¹' L f (block j m n) ∈ residual U := by
  have iff' (hu : IsOpen U) (S : Set (X J)) :
      IsMeagre (U \ S) ↔ (Subtype.val : U → X J) ⁻¹' S ∈ residual U := by
    rw [sdiff_eq, meagre_on_iff hu, preimage_compl, IsMeagre, compl_compl]
  exact ⟨fun h => ⟨h.1, h.2.1, fun n hn => (iff' h.1 _).mp (h.2.2 n hn)⟩,
    fun h => ⟨h.1, h.2.1, fun n hn => (iff' h.1 _).mpr (h.2.2 n hn)⟩⟩

end LS
