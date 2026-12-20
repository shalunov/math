module
public import SKLFinite
public import SKLShift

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

theorem l_read_limit (hs : s ∈ Icc 0 1) (hq : q ∈ Icc 0 1) (gap : s < q)
    (ha : ∀ᵐ z : ↥Band ∂α, z.val ≤ q)
    (hL : cloneOriginalContinuationCertificate hg.le hb ((β^2/2) • D) α s L)
    (u : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun k => (lCut hg hb D α s q u k).real S) atTop
      (𝓝 (((L u).map (timeMean β 0)).real S)) := by
  let A := timeMean β (0 : Fin 1) ⁻¹' S
  have hA : MeasurableSet A := (mean_tame β 0).1 hS
  let B := A.indicator (1 : History 1 → ℝ)
  have e (p : History 1) : |B p| ≤ 1 := by
    by_cases h : p ∈ A <;> simp [B,h]
  have c : Measurable B := measurable_const.indicator hA
  have r (μ : Measure (History 1)) : (μ.map (timeMean β 0)).real S = ∫ x, B x ∂μ := by
    rw [Measure.real_def,Measure.map_apply (mean_tame β 0).1 hS,
      integral_indicator_one hA]
    rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [clone_original_bridge_cut_read_all_tests hg.le hb _ hs hq gap.le ha hL ε hε]
    with k hk
  have a := hk u B c e
  rw [clone_original_cut_read_actual_bind hg.le hb _ B ⟨c,1,e⟩ k u] at a
  rw [Real.dist_eq,lCut,r,r]
  exact a

theorem l_floor (β s : ℝ) (hq : q ∈ Icc 0 1) :
    Tendsto (fun k => β^2*(level k (clockIndex k q)-s)) atTop (𝓝 (β^2*(q-s))) :=
  ((tracks_floor (r:=fun _ => q) (fun _ => hq) tendsto_const_nhds).2.sub_const s).const_mul _

theorem l_same_law [F.NeBot] (j : F ≤ atTop) (hs : s ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (gap : s < q) (ha : ∀ᵐ z : ↥Band ∂α, z.val ≤ q)
    (hL : cloneOriginalContinuationCertificate hg.le hb ((β^2/2) • D) α s L)
    (p : ∀ᶠ k in F, lPanel hg hb D α s q u k ≤ lBase (β^2*(q-s)) u C)
    (n : ν ≤ lBase (β^2*(q-s)) u C)
    (t : LapTest (lPanel hg hb D α s q u) ν (lBase (β^2*(q-s)) u C) F)
    (S : Set ℝ) (hS : MeasurableSet S) :
    ((L u).map (timeMean β 0)).real S =
      ∫ m in S, lRatio (cloneThermalMeanPartition Γ β D s u) u (β^2*(q-s)) ν m
        ∂meanThermal Γ hb D s u := by
  have := l_therm_prob hg hb D s u
  refine tendsto_nhds_unique ((l_read_limit (hg:=hg) hs hq gap ha hL u hS).mono_left j) ?_
  apply (l_ratio_set (μ:=meanThermal Γ hb D s u) (thermal_full_support hg hb D s u)
    p n t (cloneThermalMeanPartition Γ β D s u) ((l_floor β s hq).mono_left j) S).congr'
  filter_upwards [p] with k hk using (l_finite_set hk hS).symm

-- REPORTS
end SK
end
end
#check SK.l_read_limit
#print axioms SK.l_read_limit
#check SK.l_floor
#print axioms SK.l_floor
#check SK.l_same_law
#print axioms SK.l_same_law
