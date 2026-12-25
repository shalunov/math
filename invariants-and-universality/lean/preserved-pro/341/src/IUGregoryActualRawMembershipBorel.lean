import IUGregoryActualCanonicalRawMembershipWFPart
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open Set Function MeasureTheory
open scoped Classical

universe u
namespace InvariantsUniversality.GregoryFragment

/-- A varying raw address uses countably many discrete fibers;
hence evaluating the actual membership bit does not require
measurable choice of a structural certificate. -/
theorem measurableSet_rawMem_varying {Z : Type u} [MeasurableSpace Z]
    (E : Z→ℕ→ℕ→Bool) (a b : Z→ℕ)
    (hE : ∀ i j,Measurable (fun z=>E z i j)) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {z | rawMem (E z) (a z) (b z)} := by
  have eq : {z | rawMem (E z) (a z) (b z)} =
      ⋃ i : ℕ,⋃ j : ℕ,(a ⁻¹' {i}) ∩ (b ⁻¹' {j}) ∩ ((fun z=>E z i j) ⁻¹' {true}) := by
    ext z
    simp only [rawMem,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
    exact ⟨fun h=>⟨a z,b z,⟨rfl,rfl⟩,h⟩,
      fun ⟨i,j,⟨h₁,h₂⟩,h₃⟩=>by simpa only [h₁,h₂] using h₃⟩
  rw [eq]
  exact MeasurableSet.iUnion (fun i=>MeasurableSet.iUnion (fun j=>
    (((measurableSet_singleton i).preimage ha).inter ((measurableSet_singleton j).preimage hb)).inter
      ((measurableSet_singleton true).preimage (hE i j))))

end InvariantsUniversality.GregoryFragment
