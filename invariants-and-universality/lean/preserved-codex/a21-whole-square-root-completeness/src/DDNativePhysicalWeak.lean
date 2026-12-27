import DDNativePhysicalMixture
import DDNativeCylinderWeak
import DDNativeMixedErgodic
open ToralAbC Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration ToralAbC.Nested.Descent.Shift
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩
set_option warningAsError true
noncomputable def extendFinite (I : Finset ℤ) (b : I → Letter) (i : ℤ) : Letter :=
  if h : i ∈ I then b ⟨i,h⟩ else default

theorem singleton_cylinder_eq (I : Finset ℤ) (b : I → Letter) :
    cylinder (α := fun _ : ℤ => Letter) I {b} = physicalCylinder I (extendFinite I b) := by
  ext x
  rw [mem_cylinder, mem_singleton_iff]
  simp only [physicalCylinder, mem_iInter, mem_preimage, mem_singleton_iff]
  constructor
  · intro h i hi
    simpa [extendFinite, hi, Finset.restrict] using congrFun h ⟨i,hi⟩
  · intro h
    funext i
    simpa [extendFinite, i.property, Finset.restrict] using h i.val i.property
theorem finite_pattern_tendsto (T : Trees) (e : Tolerances)
    (I : Finset ℤ) (W : Set (I → Letter)) :
    Tendsto (fun n => (stageProbability T e n : Measure (Tape Letter))
      (cylinder (α := fun _ : ℤ => Letter) I W)) atTop
      (𝓝 ((torusProbability T e : Measure (Tape Letter))
        (cylinder (α := fun _ : ℤ => Letter) I W))) := by
  let K : Finset (I → Letter) := Finset.univ.filter (· ∈ W)
  let C : (I → Letter) → Set (Tape Letter) := fun b => cylinder (α := fun _ : ℤ => Letter) I {b}
  have hrepr : cylinder (α := fun _ : ℤ => Letter) I W = ⋃ b ∈ K, C b := by
    ext x
    simp only [mem_cylinder, mem_iUnion, C, mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨I.restrict x, by simp [K,hx], rfl⟩
    · rintro ⟨b,hb,hx⟩
      have hbw : b ∈ W := by simpa [K] using hb
      simpa [hx] using hbw
  have hdisj : (↑K : Set (I → Letter)).PairwiseDisjoint C := by
    intro b _ c _ hne
    change Disjoint (C b) (C c)
    rw [Set.disjoint_left]
    intro x hb hc
    simp only [C, mem_cylinder, mem_singleton_iff] at hb hc
    exact hne (hb.symm.trans hc)
  have hm (b : I → Letter) : MeasurableSet (C b) := by
    change MeasurableSet (cylinder (α := fun _ : ℤ => Letter) I {b})
    rw [singleton_cylinder_eq]
    exact physicalCylinder_measurable _ _
  have hsum (μ : Measure (Tape Letter)) :
      μ (cylinder (α := fun _ : ℤ => Letter) I W) = ∑ b ∈ K, μ (C b) := by
    rw [hrepr]
    exact measure_biUnion_finset hdisj (fun b _ => hm b)
  simp only [hsum]
  apply tendsto_finsetSum K
  intro b _
  simpa only [C, singleton_cylinder_eq] using
    stage_probability_cylinder_tendsto T e I (extendFinite I b)
 
theorem physical_weak_limit (T : Trees) (e : Tolerances) :
    Tendsto (stageProbability T e) atTop (𝓝 (torusProbability T e)) := by
  apply Paired.Native.probability_tendsto_of_cylinders
  intro s hs
  obtain ⟨I,W,_,rfl⟩ := (mem_measurableCylinders _).mp hs
  simpa only [measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (finite_pattern_tendsto T e I W)
theorem physical_paths (T : Trees) (e : Tolerances) :
    ∀ᵐ x ∂torusItineraryLaw T e, Paired.paths T e x :=
  paths_of_physical_weak_limit T e (physical_weak_limit T e)

theorem physical_factor_product_ergodic (T : Trees) (e : Tolerances) :
    Ergodic Paired.pairStep ((torusProbability T e).prod (torusProbability T e) :
      Measure (Tape Letter × Tape Letter)) := by
  apply Paired.mixed_stationary_product_ergodic T e
    (uniformStageWeight T e) (uniformStageWeight_sum T e) (φ := id) strictMono_id
  · have hf : stageProbability T e = Paired.mixedLevels T e (uniformStageWeight T e)
          (uniformStageWeight_sum T e) := funext (stageProbability_eq_mixedLevels T e)
    simpa only [Function.comp_id, ← hf] using physical_weak_limit T e
  · exact torusItinerary_stationary T e

#print axioms physical_weak_limit
#print axioms physical_paths
#print axioms physical_factor_product_ergodic
end ToralAbC.Nested.DualGauge.Native
