import IU211Flip
import IU211Perm
import IU211Mix

/-! Least-Supports.tex 147–150. Positive probability on one finite row section. -/
open Set Filter MeasureTheory
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

/-- Each error budget may select a different finite head. The countable union
of the collision events is conull, so almost every first array has a positive
section for at least one head. -/
theorem prob_hits {f : Ω → C} (mf : Measurable f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ F : Window,
      1 - ε ≤ (μ.prod μ).real {z | f z.1 = f (mix ↑F z.1 z.2)}) :
    ∀ᵐ x ∂μ, ∃ F : Window, ∃ᶠ y in ae μ, f (mix ↑F x y) = f x := by
  let E (F : Window) := {z : Ω × Ω | f z.1 = f (mix ↑F z.1 z.2)}
  have m : MeasurableSet (⋃ F, E F) := MeasurableSet.iUnion fun F =>
    measurableSet_eq_fun (mf.comp measurable_fst) (mf.comp (mix_mp ↑F).measurable)
  have full : 1 ≤ (μ.prod μ).real (⋃ F, E F) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨F,hF⟩ := h ε hε
    exact sub_le_iff_le_add.mp (hF.trans (measureReal_mono (subset_iUnion E F)))
  have a : ∀ᵐ z ∂μ.prod μ, z ∈ ⋃ F, E F := by
    apply (mem_ae_iff_prob_eq_one m).mpr
    have e := congrArg ENNReal.ofReal (le_antisymm measureReal_le_one full)
    rwa [ofReal_measureReal, ENNReal.ofReal_one] at e
  filter_upwards [Measure.ae_ae_of_ae_prod a] with x hx
  by_contra! hn
  obtain ⟨y,hy,hn'⟩ := (hx.and (ae_all_iff.mpr hn)).exists
  obtain ⟨F,hF⟩ := mem_iUnion.mp hy
  exact hn' F (Eq.symm hF)

end InvariantsUniversality.RowCore
