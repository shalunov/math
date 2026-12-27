import DGNativeReflectedLaw
import DDNativeMixedErgodic
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Decoration
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Native
noncomputable section
variable [MeasurableSpace Letter] [BorelSpace Letter]

omit [BorelSpace Letter] in
private theorem mixed_fst_cylinder_local {S : Set (Tape Letter)}
    (hS : S ∈ measurableCylinders (fun _ : ℤ => Letter)) :
    IsClopen (Prod.fst ⁻¹' S : Set TapePair) ∧
      ∃ K : Nat, ∀ x y : TapePair, equalOnRadius K x y →
        (x ∈ (Prod.fst ⁻¹' S : Set TapePair) ↔ y ∈ (Prod.fst ⁻¹' S : Set TapePair)) := by
  obtain ⟨I,U,_,rfl⟩ := (mem_measurableCylinders S).mp hS
  constructor
  · have hu : IsClopen U := isClopen_discrete _
    exact (hu.preimage (Finset.continuous_restrict I)).preimage continuous_fst
  · let K := I.sup Int.natAbs
    refine ⟨K,?_⟩
    intro x y h
    have eq : I.restrict x.1 = I.restrict y.1 := by
      funext i
      have hi : i.val.natAbs ≤ K := Finset.le_sup (f:=Int.natAbs) i.property
      have hZ : (i.val.natAbs:ℤ) ≤ K := by exact_mod_cast hi
      have h₁ := Int.le_natAbs (a:=i.val)
      have h₂ := Int.le_natAbs (a:=-i.val)
      rw [Int.natAbs_neg] at h₂
      exact (h i.val (by omega) (by omega)).1
    change I.restrict x.1 ∈ U ↔ I.restrict y.1 ∈ U
    rw [eq]

private theorem mixed_fst_prod_real (μ : ProbabilityMeasure (Tape Letter)) (S : Set (Tape Letter)) :
    (μ.prod μ : Measure TapePair).real (Prod.fst ⁻¹' S) = (μ : Measure _).real S := by
  have h : (Prod.fst ⁻¹' S : Set TapePair) = S ×ˢ Set.univ := by ext x; simp
  rw [h,measureReal_def,ProbabilityMeasure.toMeasure_prod,Measure.prod_prod,measure_univ,mul_one]
  rfl

open ToralAbC.Nested.Channel
theorem equal_deterministic_mixed_limits (T : Trees) (e : Tolerances)
    (j : ∀ n, Nested.Variable.Row T n)
    (w : ∀ n, Nested.Variable.Row T n → ℝ≥0∞) (hw : ∀ n, ∑ r, w n r=1)
    {μ ν : ProbabilityMeasure (Tape Letter)} {φ ψ : Nat → Nat}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hμ : Tendsto (levels T e j ∘ φ) atTop (𝓝 μ))
    (hν : Tendsto (mixedLevels T e w hw ∘ ψ) atTop (𝓝 ν)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_generate_finite (measurableCylinders _) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders _ (by simp)
  intro S hS
  have hcl := mixed_fst_cylinder_local hS
  obtain ⟨K,hK⟩ := hcl.2
  let p := (μ : Measure (Tape Letter)).real S
  let r := (ν : Measure (Tape Letter)).real S
  have hpr : p = r := by
    by_contra he
    let eps := |p-r|/4
    have hε : 0 < eps := div_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (by positivity)
    obtain ⟨N,hN⟩ := exists_nat_gt (4/eps)
    let n := max K N
    have hwidth : K ≤ widthAt T e n := (le_max_left _ _).trans (Nat.le_of_succ_le (width_grow T e n))
    have hN' : (N:ℝ) ≤ Scale.R (n+1) := by
      exact_mod_cast (le_max_right K N).trans (by have h := R_linear (n+1); omega)
    have hpos : (0:ℝ) < Scale.R (n+1) := by linarith [R_real (n+1)]
    have hsmall : 4/(Scale.R (n+1):ℝ) < eps := by
      apply (div_lt_iff₀ hpos).mpr
      have H := (div_lt_iff₀ hε).mp hN
      simpa only [mul_comm] using H.trans_le (mul_le_mul_of_nonneg_right hN' hε.le)
    have ha := limiting_empirical_mass T e j hφ hμ n K (Prod.fst ⁻¹' S) hcl.1 hwidth hK
    have hb := mixed_limiting_empirical_mass T e w hw hψ hν n K (Prod.fst ⁻¹' S) hcl.1 hwidth hK
    rw [mixed_fst_prod_real] at ha hb
    let b := mean (lowScore T e (n:=n) (Prod.fst ⁻¹' S))
    change |b-p| ≤ _ at ha
    change |b-r| ≤ _ at hb
    have hc : |p-r| ≤ |b-p|+|b-r| := by
      rw [show p-r = (p-b)+(b-r) by ring, abs_sub_comm b p]
      exact abs_add_le _ _
    dsimp [eps] at hsmall
    linarith [ha,hb,hc,hsmall,abs_nonneg (p-r)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hpr

theorem reflected_subseq_matches_mixed (T : Trees) (e : Tolerances)
    (j k : ∀ n, Nested.Variable.Row T n)
    (w : ∀ n, Nested.Variable.Row T n → ℝ≥0∞) (hw : ∀ n, ∑ r, w n r=1)
    {ν : ProbabilityMeasure (Tape Letter)} {ψ : Nat → Nat}
    (hψ : StrictMono ψ) (hν : Tendsto (mixedLevels T e w hw ∘ ψ) atTop (𝓝 ν)) :
    ∃ (η : ProbabilityMeasure TapePair) (φ : Nat → Nat),
      StrictMono φ ∧ Tendsto (reflectedLevels T e j k ∘ φ) atTop (𝓝 η) ∧
      MeasurePreserving counterShift (η : Measure TapePair) (η : Measure TapePair) ∧
      η.map Prod.fst = ν ∧ η.map Prod.snd = ν ∧
      (∀ᵐ x ∂(ν : Measure (Tape Letter)), paths T e x) := by
  obtain ⟨η,φ,hφ,hη,hs,h₁,h₂,hp,_⟩ := reflected_subseq T e j k
  have ha := equal_deterministic_mixed_limits T e j w hw hφ hψ h₁ hν
  have hb := equal_deterministic_mixed_limits T e k w hw hφ hψ h₂ hν
  exact ⟨η,φ,hφ,hη,hs,ha,hb,ha ▸ hp⟩
end
end ToralAbC.Nested.Descent.Shift.Paired
