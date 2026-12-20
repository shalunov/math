module
public import SKClonePhysicalBridgeGridMass
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Topology.Ultrafilter

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace SK

set_option maxHeartbeats 2000000 in
/-- A family dominated by one fixed finite measure has an exact
cofinal weak limit which is still dominated. We extract the positive
measure and its positive complement together; this avoids pretending
that weak convergence is setwise convergence or that portmanteau gives
two-sided bounds on open sets. -/
theorem clone_bridge_dominated_weak_limit (base : FiniteMeasure ℝ)
    (f : ℕ→FiniteMeasure ℝ) (h : ∀ k,(f k).toMeasure≤base.toMeasure) :
    ∃ (U : Ultrafilter ℕ) (l : FiniteMeasure ℝ), (U : Filter ℕ)≤atTop ∧
      Tendsto f U (𝓝 l) ∧ l.toMeasure≤base.toMeasure := by
  let ε (n : ℕ) : ℝ≥0 := ⟨1/((n:ℝ)+1),by positivity⟩
  have hε : Tendsto ε atTop (𝓝 0) := NNReal.tendsto_coe.mp (by
    change Tendsto (fun n : ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0)
    exact tendsto_one_div_add_atTop_nhds_zero_nat)
  have hT := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ:=base.toMeasure))
  choose K hK hTail using fun n=>hT (ε n) (show 0<(ε n:ℝ≥0∞) from ENNReal.coe_pos.mpr
    (show 0<ε n from by change 0<(1/((n:ℝ)+1)); positivity))
  let C := {μ : FiniteMeasure ℝ | μ.mass≤base.mass ∧ ∀ n,μ (K n)ᶜ≤ε n}
  have hC : IsCompact C :=
    isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le _ hε hK (Or.inl inferInstance)
  have hm (μ : FiniteMeasure ℝ) (hm : μ.toMeasure≤base.toMeasure) : μ∈C := by
    refine ⟨?_,?_⟩
    · apply ENNReal.coe_le_coe.mp
      simpa only [FiniteMeasure.ennreal_mass] using hm Set.univ
    · intro n
      apply ENNReal.coe_le_coe.mp
      rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact (hm _).trans (hTail n base.toMeasure (mem_singleton _))
  let g (k : ℕ) : FiniteMeasure ℝ :=
    ⟨base.toMeasure-(f k).toMeasure,isFiniteMeasure_of_le _ Measure.sub_le⟩
  let S := fun k=>(f k,g k)
  have hS (k : ℕ) : S k∈C×ˢC := ⟨hm _ (h k),hm _ Measure.sub_le⟩
  obtain ⟨t,_,hcluster⟩ := (hC.prod hC).exists_mapClusterPt
    (f:=atTop) (u:=S) (tendsto_principal.mpr (Eventually.of_forall hS))
  obtain ⟨U,hU,hLimit⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have l₁ : Tendsto f U (𝓝 t.1) := (continuous_fst.tendsto t).comp hLimit
  have l₂ : Tendsto g U (𝓝 t.2) := (continuous_snd.tendsto t).comp hLimit
  have eq (k : ℕ) : g k+f k=base := FiniteMeasure.toMeasure_injective
    (Measure.sub_add_cancel_of_le (h k))
  have hSum := (l₂.add l₁).congr' (Eventually.of_forall eq)
  have he : t.2+t.1=base := tendsto_nhds_unique hSum tendsto_const_nhds
  refine ⟨U,t.1,hU,l₁,?_⟩
  rw [← he]
  exact Measure.le_add_left le_rfl

end SK
end
end
#print axioms SK.clone_bridge_dominated_weak_limit
