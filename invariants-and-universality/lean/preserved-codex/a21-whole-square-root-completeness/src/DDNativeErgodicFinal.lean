import DDNativeErgodic
import DDNativeVarianceLimit
import DDNativeMarginalLimit

noncomputable section
open Function Set Filter MeasureTheory Topology
open scoped symmDiff Classical ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
theorem ergodic_of_cylinder_variance256 {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    (C : Set (Set X)) (hmeas : ∀ t ∈ C, MeasurableSet t)
    (hdense : ∀ (s : Set X), MeasurableSet s → ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ C, μ.real (t ∆ s) < ε)
    (hvar : ∀ t ∈ C, ∃ n : Nat,
      2* μ.real t * (1 - μ.real t) ≤ 256 * μ.real (t ∆ ((f^[n]) ⁻¹' t))) :
    Ergodic f μ := by
  apply Ergodic.of_preimage_eq hf
  intro s hs hfs
  let p := μ.real s
  have hpn : 0 ≤ p := measureReal_nonneg
  have hpu : p ≤ 1 := by
    have h := measureReal_mono (μ:=μ) (subset_univ s)
    rwa [probReal_univ] at h
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h0 : p = 0
  · right
    apply ae_iff.mpr
    have hh : {x | ¬ x ∉ s} = s := by ext x; simp
    rw [hh]
    exact (measureReal_eq_zero_iff (μ:=μ)).mp h0
  by_cases h1 : p = 1
  · left
    apply ae_iff.mpr
    have hs0 : μ.real sᶜ = 0 := by rw [measureReal_compl hs,probReal_univ,← show p = μ.real s from rfl,h1,sub_self]
    exact (measureReal_eq_zero_iff (μ:=μ)).mp hs0
  exfalso
  have hp0 : 0 < p := lt_of_le_of_ne hpn (Ne.symm h0)
  have hp1 : 0 < 1-p := sub_pos.mpr (lt_of_le_of_ne hpu h1)
  let ε := min (p/2) (min ((1-p)/2) (p*(1-p)/2048))
  have hε : 0 < ε := lt_min (div_pos hp0 (by norm_num)) (lt_min (div_pos hp1 (by norm_num))
    (div_pos (mul_pos hp0 hp1) (by norm_num)))
  obtain ⟨t, ht, hnear⟩ := hdense s hs ε hε
  let q := μ.real t
  let d := μ.real (t ∆ s)
  have hε₁ : ε ≤ p/2 := min_le_left _ _
  have hε₂ : ε ≤ (1-p)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε ≤ p*(1-p)/2048 := (min_le_right _ _).trans (min_le_right _ _)
  have hpq : p ≤ q+d := by
    have h := measureReal_le_gap (μ:=μ) s t
    rwa [symmDiff_comm s t] at h
  have hqp : q ≤ p+d := measureReal_le_gap t s
  have ha : p/2 ≤ q := by linarith
  have hb : (1-p)/2 ≤ 1-q := by linarith
  have hc := mul_le_mul ha hb (by linarith : 0 ≤ (1-p)/2) (by linarith : 0 ≤ q)
  obtain ⟨n, hn⟩ := hvar t ht
  have he := invariant_approx_error hf hs (hmeas t ht) hfs n
  have hpos : 0 < p*(1-p) := mul_pos hp0 hp1
  linarith only [hc,hn,he,hpos,hnear,hε₃]


end ToralAbC.Nested.Descent.Shift.Paired.Native

namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

theorem R_linear (n : Nat) : n+1 ≤ Scale.R n := by
  induction n with
  | zero => have h := R_large 0; omega
  | succ n ih =>
    have h := R_triple n
    omega

variable (T : Trees) (e : Tolerances)
variable [MeasurableSpace Letter] [BorelSpace Letter]

theorem limiting_empirical_mass (j : ∀ k, Row T k) {μ : ProbabilityMeasure (Int → Letter)}
    {φ : Nat → Nat} (hφ : StrictMono φ) (hμ : Tendsto (levels T e j ∘ φ) atTop (𝓝 μ))
    (n K : Nat) (S : Set (TapePair Letter)) (hS : IsClopen S)
    (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    |mean (lowScore T e (n:=n) S)-(μ.prod μ : Measure (TapePair Letter)).real S| ≤ 4/(Scale.R (n+1):ℝ) := by
  have hL : Tendsto (fun k => (levels T e j (φ k)).prod (levels T e j (φ k))) atTop (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ,μ)).comp (hμ.prodMk_nhds hμ)
  have h := probabilityReal_limit_clopen hL hS
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub h).abs) tendsto_const_nhds
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (n+1))] with k hk
  have hd : n+1+(φ k-(n+1)) = φ k := by omega
  have H := empirical_cylinder_mass T e (n:=n) j (φ k-(n+1)) K S hK hlocal
  simpa only [hd] using H

theorem stationary_product_ergodic (j : ∀ k, Row T k) {μ : ProbabilityMeasure (Int → Letter)}
    {φ : Nat → Nat} (hφ : StrictMono φ) (hμ : Tendsto (levels T e j ∘ φ) atTop (𝓝 μ))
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
    have hm := limiting_empirical_mass T e j hφ hμ n K S hc hk hlocal
    let q := mean (lowScore T e (n:=n) S)
    change |q-p| ≤ 4/(Scale.R (n+1):ℝ) at hm
    have ⟨ha,hb⟩ := abs_le.mp (hm.trans hsmall.le)
    have h₁ : p/2 ≤ q := by linarith [show ε ≤ p/2 from min_le_left _ _]
    have h₂ : (1-p)/2 ≤ 1-q := by linarith [show ε ≤ (1-p)/2 from min_le_right _ _]
    have hprod := mul_le_mul h₁ h₂ (by linarith : 0 ≤ (1-p)/2) (by linarith : 0 ≤ q)
    let J := countCols T e n * DualGauge.copies T e n * widthAt T e n
    refine ⟨J,?_⟩
    have H := limiting_deep_variance T e j hφ hμ n hc K hk hlocal
    change 2*q*(1-q) ≤ 64*(μ.prod μ : Measure (TapePair Letter)).real (S ∆ ((pairStep^[J]) ⁻¹' S)) at H
    change 2*p*(1-p) ≤ 256*(μ.prod μ : Measure (TapePair Letter)).real (S ∆ ((pairStep^[J]) ⁻¹' S))
    linarith only [H,hprod]

#print axioms stationary_product_ergodic
end ToralAbC.Nested.Descent.Shift.Paired
