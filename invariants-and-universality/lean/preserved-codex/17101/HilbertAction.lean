import HostCategory
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

namespace IU17101

open MeasureTheory TopologicalSpace
open scoped ENNReal

/-- The left regular representation on real L² of Haar probability measure
is strongly continuous. The distance to the identity, viewed in L², is
moved by every nonidentity element. -/
theorem hilbert_action (G : MG) [CompactSpace G] (x : G) (hx : x ≠ 1) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (ρ : G →* (E →L[ℝ] E)),
      (∀ g y, ‖ρ g y‖ = ‖y‖) ∧ (∀ y, Continuous fun g => ρ g y) ∧ ∃ v, ρ x v ≠ v := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let K : PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  let T : G → C(G, G) := fun g => ⟨fun z => g⁻¹ * z, continuous_const.mul continuous_id⟩
  have hT : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_fst.inv.mul continuous_snd)
  have hm (g : G) : MeasurePreserving (T g) μ μ := measurePreserving_mul_left μ g⁻¹
  let ρ : G →* (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
    { toFun := fun g => (Lp.compMeasurePreservingₗᵢ ℝ (T g) (hm g)).toContinuousLinearMap
      map_one' := by
        apply ContinuousLinearMap.ext
        intro y
        change Lp.compMeasurePreserving (T 1) (hm 1) y = y
        have h : ⇑(T 1) = id := by funext z; simp [T]
        simp only [h, Lp.compMeasurePreserving_id_apply]
      map_mul' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro y
        change Lp.compMeasurePreserving (T (a * b)) (hm (a * b)) y =
          Lp.compMeasurePreserving (T a) (hm a) (Lp.compMeasurePreserving (T b) (hm b) y)
        have h : ⇑(T (a * b)) = (T b) ∘ (T a) := by
          funext z
          simp [T, mul_assoc]
        simpa only [h] using Lp.compMeasurePreserving_comp_apply y (hm b) (hm a) }
  refine ⟨Lp ℝ 2 μ, inferInstance, inferInstance, inferInstance, ρ, ?_, ?_, ?_⟩
  · exact fun g y => Lp.norm_compMeasurePreserving y (hm g)
  · intro y
    exact (continuous_const (y := y)).compMeasurePreservingLp hT hm ENNReal.ofNat_ne_top
  · let f : C(G, ℝ) := ⟨fun z => dist z 1, continuous_id.dist continuous_const⟩
    refine ⟨ContinuousMap.toLp 2 μ ℝ f, fun h => hx ?_⟩
    change ContinuousMap.toLp 2 μ ℝ (f.comp (T x)) = ContinuousMap.toLp 2 μ ℝ f at h
    have he := ContinuousMap.toLp_injective μ h
    have hx' := congrArg (fun u : C(G, ℝ) => u x) he
    simpa [T, f, eq_comm] using hx'

end IU17101
