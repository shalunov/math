module
public import SKLFamily

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
open ScalarCascade
variable {Γ β s q t u v a b m δ C : ℝ} {D : Kern} {hg : 0 < Γ} {hb : 0 < β}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
variable {L : Kernel ℝ (History 1)}
variable {μ ν : Measure ℝ} {F : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → Measure ℝ}

theorem l_ratio_injective {Z : ℝ} (hZ : 0 < Z) {A B : ℝ}
    (n : ν ≤ lBase v u A) (p : μ ≤ lBase v u B)
    (e : lRatio Z u v ν = lRatio Z u v μ) : ν = μ := by
  have r (x : ℝ) : mgf id ν x = mgf id μ x :=
    mul_left_cancel₀ (by positivity : Z * Real.exp (-u*x-v*x^2/2) ≠ 0) (congrFun e x)
  have := l_base_finite v u A
  have := l_base_finite v u B
  have := isFiniteMeasure_of_le _ n
  have := isFiniteMeasure_of_le _ p
  apply Measure.ext_of_complexMGF_id_eq
  apply (l_entire n).eq_of_frequently_eq (z₀:=0) (l_entire p)
  have a : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  apply a.frequently
  exact (Eventually.of_forall fun x => by simp [complexMGF_ofReal,r]).frequently

theorem l_all_tests {base : Measure ℝ} [IsFiniteMeasure base]
    (p : ∀ᶠ k in atTop, P k ≤ base)
    (uniq : ∀ (G : Filter ℕ) [G.NeBot], G ≤ atTop →
      ∀ μ : Measure ℝ, μ ≤ base → LapTest P μ base G → μ = ν) : LapTest P ν base atTop := by
  intro f c i
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra bad
  choose φ hφ hbad using frequently_atTop.mp (not_eventually.mp bad)
  have b : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨U,μ,j,n,t⟩ := l_extract (P:=P ∘ φ) (b.eventually p)
  have e : μ = ν := by
    apply uniq (Filter.map φ U) (b.mono_left j) μ n
    intro g a l
    exact tendsto_map'_iff.mpr (t g a l)
  subst μ
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp (t f c i) ε hε).exists
  exact hbad k hk

theorem l_unique_law (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (s u v : ℝ) {A B : ℝ}
    (n : ν ≤ lBase v u A) (p : μ ≤ lBase v u B)
    (h : ∀ S : Set ℝ, MeasurableSet S →
      (∫ m in S, lRatio (cloneThermalMeanPartition Γ β D s u) u v ν m ∂meanThermal Γ hb D s u) =
      ∫ m in S, lRatio (cloneThermalMeanPartition Γ β D s u) u v μ m ∂meanThermal Γ hb D s u) :
    ν = μ := by
  have := l_therm_prob hg hb D s u
  apply l_ratio_injective (clone_thermal_mean_partition_pos hg.le hb D s u) n p
  exact analytic_likelihood_unique (μ:=meanThermal Γ hb D s u) (thermal_full_support hg hb D s u)
    (l_ratio_analytic n _ _ _) (l_ratio_analytic p _ _ _) h

-- REPORTS
end SK
end
end
#check SK.l_ratio_injective
#print axioms SK.l_ratio_injective
#check SK.l_all_tests
#print axioms SK.l_all_tests
#check SK.l_unique_law
#print axioms SK.l_unique_law
