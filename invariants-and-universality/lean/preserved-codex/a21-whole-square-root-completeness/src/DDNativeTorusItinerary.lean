import DDNativeLimitLabel
import DDStationary
import DDNativeCylinderLimit
set_option warningAsError true
open ToralAbC MeasureTheory
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration ToralAbC.Nested.Descent.Shift
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩
noncomputable def torusItinerary (T : Trees) (e : Tolerances) (x : Torus) : Tape Letter :=
  fun i => limitingPhysicalLabel T e (((realized e T).torus ^ i) x)
theorem torusItinerary_measurable (T : Trees) (e : Tolerances) : Measurable (torusItinerary T e) := by
  apply Measurable.of_eval
  intro i
  exact (limitingPhysicalLabel_measurable T e).comp (((realized e T).torus ^ i).continuous.measurable)
theorem torusItinerary_equivariant (T : Trees) (e : Tolerances) (x : Torus) :
    torusItinerary T e ((realized e T).torus x) = ToralAbC.Nested.Descent.Shift.step (torusItinerary T e x) := by
  funext i
  simp only [torusItinerary,ToralAbC.Nested.Descent.Shift.step,zpow_add,zpow_one,Homeomorph.mul_apply]
noncomputable def torusItineraryLaw (T : Trees) (e : Tolerances) : Measure (Tape Letter) :=
  area.map (torusItinerary T e)
theorem torusItinerary_stationary (T : Trees) (e : Tolerances) :
    MeasurePreserving ToralAbC.Nested.Descent.Shift.step (torusItineraryLaw T e) (torusItineraryLaw T e) := by
  refine ⟨Paired.step_continuous.measurable,?_⟩
  unfold torusItineraryLaw
  rw [Measure.map_map Paired.step_continuous.measurable (torusItinerary_measurable T e)]
  have he : (ToralAbC.Nested.Descent.Shift.step ∘ torusItinerary T e) = torusItinerary T e ∘ (realized e T).torus := by
    funext x
    exact (torusItinerary_equivariant T e x).symm
  have hreal : MeasurePreserving (realized e T).torus area area := (realized e T).law
  rw [he,← Measure.map_map (torusItinerary_measurable T e) hreal.measurable,hreal.map_eq]
theorem torusItineraryLaw_isProbability (T : Trees) (e : Tolerances) :
    IsProbabilityMeasure (torusItineraryLaw T e) :=
  ⟨by rw [torusItineraryLaw,Measure.map_apply (torusItinerary_measurable T e) MeasurableSet.univ]; simp⟩
open Filter
open scoped Topology symmDiff
theorem torusProjection_uniformContinuous : UniformContinuous πT := by
  have hc : UniformContinuous (fun x : ℝ => (x : C)) :=
    uniformContinuous_addMonoidHom_of_continuous (AddCircle.continuous_mk' (1:ℝ))
  exact (hc.comp uniformContinuous_fst).prodMk (hc.comp uniformContinuous_snd)
theorem lift_torus_convergence (R : ℕ → Lift) (S : Lift)
    (h : TendstoUniformly (fun n => (R n).up) S.up atTop) :
    Tendsto (fun n => (⟨(R n).torus, (R n).torus.continuous⟩ : C(Torus,Torus)))
      atTop (𝓝 (⟨S.torus,S.torus.continuous⟩ : C(Torus,Torus))) := by
  have hh := torusProjection_uniformContinuous.comp_tendstoUniformly
    (h.comp (Function.surjInv quotientT.surjective))
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K _
  exact hh.tendstoUniformlyOn

noncomputable def stageLift (T : Trees) (e : Tolerances) (n : ℕ) : Lift :=
  (route T e).T e (bits T) n
noncomputable def bundled (f : Torus ≃ₜ Torus) : C(Torus,Torus) := ⟨f,f.continuous⟩
theorem physical_forward_compactOpen (T : Trees) (e : Tolerances) :
    Tendsto (fun n => bundled (stageLift T e n).torus) atTop
      (𝓝 (bundled (realized e T).torus)) :=
  lift_torus_convergence _ _ ((route T e).converges e (bits T)).choose_spec.2.1
theorem physical_inverse_compactOpen (T : Trees) (e : Tolerances) :
    Tendsto (fun n => bundled (stageLift T e n).torus.symm) atTop
      (𝓝 (bundled (realized e T).torus.symm)) :=
  lift_torus_convergence (fun n => (stageLift T e n).symm) (realized e T).symm
    ((route T e).converges e (bits T)).choose_spec.2.2
theorem bundled_mul (f g : Torus ≃ₜ Torus) :
    bundled (f*g) = (bundled f).comp (bundled g) := by apply ContinuousMap.ext; intro x; exact Homeomorph.mul_apply f g x
theorem tendsto_bundled_pow {F : ℕ → Torus ≃ₜ Torus} {f : Torus ≃ₜ Torus}
    (h : Tendsto (fun n => bundled (F n)) atTop (𝓝 (bundled f))) (j : ℕ) :
    Tendsto (fun n => bundled (F n ^ j)) atTop (𝓝 (bundled (f^j))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hC := (ContinuousMap.continuous_comp' (X:=Torus) (Y:=Torus) (Z:=Torus)).tendsto
      (bundled f,bundled (f^j))
    simp only [pow_succ,bundled_mul]
    exact hC.comp (h.prodMk_nhds ih)
theorem physical_iterate_compactOpen (T : Trees) (e : Tolerances) (j : ℤ) :
    Tendsto (fun n => bundled ((stageLift T e n).torus ^ j)) atTop
      (𝓝 (bundled ((realized e T).torus ^ j))) := by
  cases j with
  | ofNat j =>
    exact tendsto_bundled_pow (physical_forward_compactOpen T e) j
  | negSucc j =>
    simpa only [Int.negSucc_eq,zpow_neg,zpow_add,zpow_natCast,zpow_one,
      ←pow_succ,←inv_pow,Homeomorph.inv_def] using
      tendsto_bundled_pow (physical_inverse_compactOpen T e) (j+1)
theorem area_map_pow (h : Torus ≃ₜ Torus) (hh : MeasurePreserving h area area) (j : ℕ) :
    MeasurePreserving (h^j) area area := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact MeasurePreserving.id area
  | succ j ih =>
    rw [pow_succ]
    exact ih.comp hh
theorem area_map_zpow (h : Lift) (j : ℤ) : MeasurePreserving (h.torus^j) area area := by
  cases j with
  | ofNat j => exact area_map_pow h.torus h.law j
  | negSucc j =>
    simpa only [Int.negSucc_eq,zpow_neg,zpow_add,zpow_natCast,zpow_one,
      ←pow_succ,←inv_pow,Homeomorph.inv_def] using
      area_map_pow h.torus.symm h.rlaw (j+1)
theorem physical_cylinder_limit (T : Trees) (e : Tolerances) (S : Finset ℤ) (a : ℤ → Letter) :
    Tendsto (fun n => area ((⋂ j ∈ S, ((stageLift T e n).torus ^ j) ⁻¹'
                              (physicalLabel T e n ⁻¹' {a j})) ∆
                              (⋂ j ∈ S, ((realized e T).torus ^ j) ⁻¹'
                              (limitingPhysicalLabel T e ⁻¹' {a j})))) atTop (𝓝 0) := by
  apply dynamic_cylinder_limit (physicalLabel_measurable T e) (limitingPhysicalLabel_measurable T e)
    (ae_eventual_limitingPhysicalLabel T e) S a
    (F:=fun n j => bundled ((stageLift T e n).torus^j))
    (f:=fun j => bundled ((realized e T).torus^j))
  · intro n j _
    exact area_map_zpow (stageLift T e n) j
  · intro j _
    exact area_map_zpow (realized e T) j
  · intro j _
    exact physical_iterate_compactOpen T e j
#print axioms physical_cylinder_limit
#print axioms physical_forward_compactOpen
#print axioms physical_inverse_compactOpen
#print axioms torusItinerary_stationary
#print axioms torusItinerary_equivariant
end ToralAbC.Nested.DualGauge.Native

