import SIOrigin

/-! The history tag, origin and second slot recover a complete pair
of a history and an actual stage-one row. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Branch Rule

theorem shift_signs (w : Word Bits 1) (r : ℕ) (g : GroupAt w r) :
    Branch.shift w r g = 0 ∧ Branch.shift w r (-g) = 0 ∧
      Branch.flip (Branch.shift w r g) = false := by
  refine ⟨translation_zero w r g, translation_zero w r (-g), ?_⟩
  rw [translation_zero]
  simp [Branch.flip]

variable (e : Tolerances)

theorem decoded_injective : Function.Injective (decoded e) := by
  intro j k h
  have hl : linked e j = linked e k :=
    (Saturation.code (s := (phase e 0).s) (realized 0 e)).injective h
  exact (finCongr ((height_next 0 e).trans
    (congrArg (height e 0 * ·) (two 0 e)))).injective hl

theorem seed_eq_iff (w v : Word Bits 1) (j k : Row e 1) :
    seed e w j = seed e v k ↔ w = v ∧ j = k := by
  constructor
  · intro h
    unfold seed Saturation.anchor Rows.tag at h
    have ht := (Fintype.equivFin (Rows.Tags 0 (height e 0))).injective h
    obtain ⟨hw,hs⟩ := Prod.mk.inj ht
    subst v
    have hp := (Saturation.code (s := (phase e 0).s) (realized 0 e)).symm.injective hs
    obtain ⟨ho,hz⟩ := Prod.mk.inj hp
    exact ⟨rfl, decoded_injective e (Prod.ext ((origin_eq_iff w _ _).mp ho) hz)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end ToralAbC.Symbolic.DepthOne
