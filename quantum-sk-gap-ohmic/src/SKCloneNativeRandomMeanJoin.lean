module
public import SKCloneMomentDetermination
public import SKCloneOriginalSharedThermalTrial
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

abbrev CloneMeanLaw := ProbabilityMeasure CloneMeanInterval

local instance : CompactSpace CloneMeanInterval := isCompact_iff_compactSpace.mp isCompact_Icc
local instance : MeasurableSpace CloneMeanLaw := borel _
local instance : BorelSpace CloneMeanLaw := ⟨rfl⟩

/-- The established compact moment-determination theorem applies to
arity at least two. Zeros are inserted only as test exponents, not as
added observations or imaginary replicas. -/
theorem clone_random_mean_law_from_fin_powers
    (μ ν : ProbabilityMeasure CloneMeanLaw)
    (h : ∀ (d : ℕ),2≤d→∀ P : Fin d→ℕ,
      (∫ x,∏ i : Fin d,cloneMomentObservable (P i) x ∂μ.toMeasure) =
      ∫ x,∏ i : Fin d,cloneMomentObservable (P i) x ∂ν.toMeasure) : μ=ν := by
  apply clone_random_mean_law_from_mixed_powers μ ν
  intro l
  let P : Fin (l.length+2)→ℕ := fun i=>if h : i.val<l.length then l.get ⟨i.val,h⟩ else 0
  have e (x : CloneMeanLaw) : (∏ i : Fin (l.length+2),cloneMomentObservable (P i) x) =
      (l.map cloneMomentObservable).prod x := by
    rw [Fin.prod_trunc (a:=l.length) (b:=2)]
    · have e₁ (i : Fin l.length) : P (Fin.castAdd 2 i)=l.get i := by simp [P,i.isLt]
      simp_rw [e₁]
      have hList : List.ofFn (fun i : Fin l.length=>cloneMomentObservable (l.get i) x) =
          l.map (fun k=>cloneMomentObservable k x) := by
        calc
          _ = (List.ofFn l.get).map (fun k=>cloneMomentObservable k x) :=
            List.ofFn_comp' l.get (fun k=>cloneMomentObservable k x)
          _ = _ := congrArg (List.map (fun k=>cloneMomentObservable k x)) (List.ofFn_get l)
      rw [← Fin.prod_ofFn,hList]
      let ev : C(CloneMeanLaw,ℝ) →* ℝ :=
        (Pi.evalMonoidHom _ x).comp ContinuousMap.coeFnMonoidHom
      exact List.prod_map_hom l cloneMomentObservable ev
    · intro i
      have e₀ : P (Fin.natAdd l.length i)=0 := by
        simp [P]
      simp [e₀,cloneMomentObservable]
  have v := h (l.length+2) (by omega) P
  simpa only [e] using v

/-- Agreement of the two actual families' mixed moments forces
equality of the complete distributions of temporal-mean laws. -/
theorem clone_native_random_mean_map_of_mixed_powers
    (P Q : ℝ→CloneMeanLaw) (hp : Measurable P) (hq : Measurable Q)
    (σ τ : ProbabilityMeasure ℝ)
    (h : ∀ (d : ℕ),2≤d→∀ w : Fin d→ℕ,
      (∫ y,∏ i : Fin d,cloneMomentObservable (w i) (P y) ∂σ.toMeasure) =
      ∫ y,∏ i : Fin d,cloneMomentObservable (w i) (Q y) ∂τ.toMeasure) :
    σ.map hp.aemeasurable = τ.map hq.aemeasurable := by
  apply clone_random_mean_law_from_fin_powers
  intro d hd w
  change
    (∫ y,∏ i : Fin d,cloneMomentObservable (w i) y ∂σ.toMeasure.map P) =
    ∫ y,∏ i : Fin d,cloneMomentObservable (w i) y ∂τ.toMeasure.map Q
  have hm : Measurable (fun y : CloneMeanLaw=>∏ i : Fin d,cloneMomentObservable (w i) y) :=
    Finset.measurable_fun_prod _ (fun i _=>(cloneMomentObservable (w i)).continuous.measurable)
  rw [integral_map hp.aemeasurable hm.aestronglyMeasurable,
    integral_map hq.aemeasurable hm.aestronglyMeasurable]
  exact h d hd w

/-- If the thermal family is the continuous actual one-site curve
and the pushed distributions coincide, a.e. actual forward field has
a thermal counterpart. The range is a countable union of compact
images; no Gaussian field enlargement or measurable choice is needed. -/
theorem clone_actual_forward_mean_in_thermal_range
    (P Q : ℝ→CloneMeanLaw) (hp : Measurable P) (hq : Continuous Q)
    (σ τ : ProbabilityMeasure ℝ)
    (h : σ.map hp.aemeasurable = τ.map hq.measurable.aemeasurable) :
    ∀ᵐ u ∂σ.toMeasure,∃ y,P u=Q y := by
  obtain ⟨K,hK,e⟩ := isSigmaCompact_range hq
  have m : MeasurableSet (range Q) := e ▸ MeasurableSet.iUnion (fun n=>(hK n).measurableSet)
  have v : σ.toMeasure (P ⁻¹' range Q)=1 := by
    rw [← Measure.map_apply hp m]
    change (σ.map hp.aemeasurable).toMeasure (range Q)=1
    rw [h]
    change (τ.toMeasure.map Q) (range Q)=1
    rw [Measure.map_apply hq.measurable m,preimage_range,measure_univ]
  have A := (mem_ae_iff_prob_eq_one (hp m)).mpr v
  filter_upwards [A] with u hu
  exact ⟨hu.choose,hu.choose_spec.symm⟩

end SK
end
end
#print axioms SK.clone_random_mean_law_from_fin_powers
#print axioms SK.clone_native_random_mean_map_of_mixed_powers
#print axioms SK.clone_actual_forward_mean_in_thermal_range
