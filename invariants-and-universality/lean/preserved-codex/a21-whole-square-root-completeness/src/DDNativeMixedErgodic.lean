import DDNativeMixedLevel
import DDNativeErgodicFinal

noncomputable section
open Function Set Filter MeasureTheory Topology
open scoped symmDiff Classical ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances)
variable [MeasurableSpace Letter] [BorelSpace Letter]

theorem mixed_limiting_deep_variance (w : ∀ k, Row T k → ℝ≥0∞) (hw : ∀ k, ∑ r, w k r=1) {μ : ProbabilityMeasure (Int → Letter)}
    {φ : Nat → Nat} (hφ : StrictMono φ) (hμ : Tendsto (mixedLevels T e w hw ∘ φ) atTop (𝓝 μ))
    (n : Nat) {S : Set (TapePair Letter)} (hS : IsClopen S)
    (K : Nat) (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    let J := countCols T e n * DualGauge.copies T e n * widthAt T e n
    let p := mean (lowScore T e (n:=n) S)
    2*p*(1-p) ≤ 64 * (μ.prod μ : Measure (TapePair Letter)).real (S ∆ ((pairStep^[J]) ⁻¹' S)) := by
  intro J p
  let D := S ∆ ((pairStep^[J]) ⁻¹' S)
  have hpre := hS.preimage (pairStep_continuous.iterate J)
  have hD : IsClopen D := by
    change IsClopen (S ∆ ((pairStep^[J]) ⁻¹' S))
    rw [Set.symmDiff_def]
    exact (hS.diff hpre).union (hpre.diff hS)
  have hL : Tendsto (fun k => (mixedLevels T e w hw (φ k)).prod (mixedLevels T e w hw (φ k))) atTop (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ,μ)).comp (hμ.prodMk_nhds hμ)
  have ht := probabilityReal_limit_clopen hL hD
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul ht)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (n+1))] with k hk
  have hd : n+1+(φ k-(n+1)) = φ k := by omega
  have H := measured_mixed_variance T e w hw n (φ k-(n+1)) S K hK hlocal
  simpa only [hd] using H

theorem mixed_limiting_empirical_mass (w : ∀ k, Row T k → ℝ≥0∞) (hw : ∀ k, ∑ r, w k r=1) {μ : ProbabilityMeasure (Int → Letter)}
    {φ : Nat → Nat} (hφ : StrictMono φ) (hμ : Tendsto (mixedLevels T e w hw ∘ φ) atTop (𝓝 μ))
    (n K : Nat) (S : Set (TapePair Letter)) (hS : IsClopen S)
    (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    |mean (lowScore T e (n:=n) S)-(μ.prod μ : Measure (TapePair Letter)).real S| ≤ 4/(Scale.R (n+1):ℝ) := by
  have hL : Tendsto (fun k => (mixedLevels T e w hw (φ k)).prod (mixedLevels T e w hw (φ k))) atTop (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ,μ)).comp (hμ.prodMk_nhds hμ)
  have h := probabilityReal_limit_clopen hL hS
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub h).abs) tendsto_const_nhds
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (n+1))] with k hk
  have hd : n+1+(φ k-(n+1)) = φ k := by omega
  have H := empirical_mixed_cylinder_mass T e (n:=n) w hw (φ k-(n+1)) K S hK hlocal
  simpa only [hd] using H

theorem mixed_stationary_product_ergodic (w : ∀ k, Row T k → ℝ≥0∞) (hw : ∀ k, ∑ r, w k r=1) {μ : ProbabilityMeasure (Int → Letter)}
    {φ : Nat → Nat} (hφ : StrictMono φ) (hμ : Tendsto (mixedLevels T e w hw ∘ φ) atTop (𝓝 μ))
    (hpres : MeasurePreserving step (μ : Measure (Int → Letter)) (μ : Measure (Int → Letter))) :
    Ergodic pairStep (μ.prod μ : Measure (TapePair Letter)) := by
  have hpres₂ : MeasurePreserving pairStep (μ.prod μ : Measure (TapePair Letter))
      (μ.prod μ : Measure (TapePair Letter)) := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact hpres.prod hpres
  apply ergodic_of_cylinder_variance256 hpres₂ (pairedCylinders Int Letter)
    (fun _ h => paired_cylinder_measurable h)
  · intro S hs ε hε
    exact paired_cylinder_density hs hε
  · intro S hS
    let p := (μ.prod μ : Measure (TapePair Letter)).real S
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hp1 : p ≤ 1 := by
      have H := measureReal_mono (μ:=(μ.prod μ : Measure (TapePair Letter))) (subset_univ S)
      rwa [probReal_univ] at H
    by_cases hz : p=0
    · exact ⟨0,by change 2*p*(1-p) ≤ _; rw [hz]; simp⟩
    by_cases ho : p=1
    · exact ⟨0,by change 2*p*(1-p) ≤ _; rw [ho]; simp⟩
    let ε := min (p/2) ((1-p)/2)
    have hε : 0 < ε :=
      lt_min (div_pos (lt_of_le_of_ne hp0 (Ne.symm hz)) (by norm_num))
        (div_pos (sub_pos.mpr (lt_of_le_of_ne hp1 ho)) (by norm_num))
    obtain ⟨K,hlocal⟩ := paired_cylinder_local hS
    obtain ⟨N,hN⟩ := exists_nat_gt (4/ε)
    let n := max K N
    have hk : K ≤ widthAt T e n := (le_max_left _ _).trans (Nat.le_of_succ_le (width_grow T e n))
    have hN' : (N:ℝ) ≤ Scale.R (n+1) := by
      exact_mod_cast (le_max_right K N).trans (by have h := R_linear (n+1); omega)
    have hpos : (0:ℝ) < Scale.R (n+1) := by linarith [R_real (n+1)]
    have hsmall : 4/(Scale.R (n+1):ℝ) < ε := by
      apply (div_lt_iff₀ hpos).mpr
      have H := (div_lt_iff₀ hε).mp hN
      simpa only [mul_comm] using H.trans_le (mul_le_mul_of_nonneg_right hN' hε.le)
    have hc := paired_cylinder_clopen hS
    have hm := mixed_limiting_empirical_mass T e w hw hφ hμ n K S hc hk hlocal
    let q := mean (lowScore T e (n:=n) S)
    change |q-p| ≤ 4/(Scale.R (n+1):ℝ) at hm
    have ⟨ha,hb⟩ := abs_le.mp (hm.trans hsmall.le)
    have h₁ : p/2 ≤ q := by linarith [show ε ≤ p/2 from min_le_left _ _]
    have h₂ : (1-p)/2 ≤ 1-q := by linarith [show ε ≤ (1-p)/2 from min_le_right _ _]
    have hprod := mul_le_mul h₁ h₂ (by linarith : 0 ≤ (1-p)/2) (by linarith : 0 ≤ q)
    let J := countCols T e n * DualGauge.copies T e n * widthAt T e n
    refine ⟨J,?_⟩
    have H := mixed_limiting_deep_variance T e w hw hφ hμ n hc K hk hlocal
    change 2*q*(1-q) ≤ 64*(μ.prod μ : Measure (TapePair Letter)).real (S ∆ ((pairStep^[J]) ⁻¹' S)) at H
    change 2*p*(1-p) ≤ 256*(μ.prod μ : Measure (TapePair Letter)).real (S ∆ ((pairStep^[J]) ⁻¹' S))
    linarith only [H,hprod]

#print axioms mixed_limiting_empirical_mass
#print axioms mixed_stationary_product_ergodic
end ToralAbC.Nested.Descent.Shift.Paired
