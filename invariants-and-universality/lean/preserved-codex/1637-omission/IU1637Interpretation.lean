import IU1637Interface

/-!
# Retained conditions and their regular-open values

The restriction of a Cohen assignment supplies a reduction. For a supported
value, the retained conditions forcing it give an actual regular-open name
on the retained order, whose interpretation is the original value.
-/

set_option autoImplicit false
set_option warningAsError true

universe u

namespace IU1637
open Cardinal Order Set EastonGround IU1637Cohen

variable {ρ : Cardinal.{u}} {X : Type u}

/-- Projection reflects compatibility and gives a reduction of every condition. -/
theorem complete_retained (hρ : ℵ₀ ≤ ρ) (S : Set X) :
    Complete {p : Cond ρ X | Retains S p} where
  reflectCompat := by
    rintro q r ⟨p, hpq, hpr⟩
    exact ⟨project S p, (project_le_iff p q).2 hpq, (project_le_iff p r).2 hpr⟩
  reduction := by
    intro p
    refine ⟨project S p, ?_⟩
    intro r hr
    obtain ⟨t, ht, htr, _⟩ := lift_refinement hρ p r hr
    exact ⟨t, htr, ht⟩

/-- The lower set of retained positive decisions can be regularized
without introducing any extra decisions. -/
theorem readable_of_supported {S : Set X} {a : PosetRO (Cond ρ X)}
    (hρ : ℵ₀ ≤ ρ) (ha : Supported S a) :
    Readable {p | Retains S p} a := by
  let U : Set (Retained ρ S) := {q | condition q.val ≤ a}
  have hU : IsLowerSet U := by
    intro q r hr hq
    exact (condition_mono (show r.val ≤ q.val from hr)).trans hq
  let b := regularOpenOfLower U hU
  have hdec (q : Retained ρ S) : condition q ≤ b ↔ condition q.val ≤ a := by
    rw [condition_le_iff, mem_regularOpenOfLower]
    constructor
    · intro h
      apply (condition_le_iff _ _).2
      apply (regularize_roSet a _).1
      intro p hp
      obtain ⟨r, hr, hra⟩ := h (project S p) ((project_le_iff p q).2 hp)
      obtain ⟨t, ht, htr, _⟩ := lift_refinement hρ p r hr
      exact ⟨t, ht, (condition_le_iff _ _).1 ((condition_mono htr).trans hra)⟩
    · intro h r hr
      exact ⟨r, le_rfl, hU hr h⟩
  refine ⟨b, le_antisymm ?_ ?_⟩
  · exact iSup_le (fun q => (hdec q.val).1 q.property)
  · intro p hp
    apply (condition_le_iff _ _).1
    have hproj := (hdec (project S p)).2 (ha p ((condition_le_iff _ _).2 hp))
    exact (condition_mono (weaken S p)).trans
      (le_iSup (fun q : {q : Retained ρ S // condition q ≤ b} => condition q.val.val)
        ⟨project S p, hproj⟩)

end IU1637
