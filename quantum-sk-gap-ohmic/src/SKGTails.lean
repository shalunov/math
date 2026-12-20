module
public import SKGTwoFlips

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}

def meanThermal (Γ : ℝ) (hb : 0 < β) (D : Kern) (s y : ℝ) :=
  (thermalTilt Γ hb D s y).map (timeMean β 0)

def fieldRatio (Γ : ℝ) (hb : 0 < β) (D : Kern) (s u y t : ℝ) :=
  cavityW Γ hb D s u / cavityW Γ hb D s y * Real.exp ((y-u)*t)

theorem field_ratio_cont (Γ : ℝ) (hb : 0 < β) (D : Kern) (s u y : ℝ) :
    Continuous (fieldRatio Γ hb D s u y) := by unfold fieldRatio;fun_prop

theorem thermal_reweight (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) (s y : ℝ) :
    thermalTilt Γ hb D s y = reweight (freeLoops 1 Γ β) (siteExponent hb D s y) := by
  rw [thermal_identification hg,conditionalSite,exact_mark]; rfl

theorem field_ratio_identity (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) (s u y : ℝ)
    {S : Set ℝ} (c : MeasurableSet S) :
    (meanThermal Γ hb D s y).real S =
    ∫ t in S, fieldRatio Γ hb D s u y t ∂meanThermal Γ hb D s u := by
  have := free_prob hg hb 1
  have m := (mean_tame (n:=1) β 0).1
  have p (z : ℝ) : Tame (siteExponent hb D s z) := spin_bounded ..
  have a := c.preimage m
  unfold meanThermal
  rw [measureReal_def,Measure.map_apply m c,← measureReal_def,thermal_reweight hg,
      reweight_real (p y) a,
      setIntegral_map c (field_ratio_cont Γ hb D s u y).aestronglyMeasurable m.aemeasurable,
      thermal_reweight hg,← integral_indicator (μ:=reweight (freeLoops 1 Γ β) (siteExponent hb D s u)) a,reweight_int (p u)]
  have b (x : History 1) :
      Real.exp (siteExponent hb D s u x) * (timeMean β 0 ⁻¹' S).indicator
        (fun w => fieldRatio Γ hb D s u y (timeMean β 0 w)) x =
        (cavityW Γ hb D s u / cavityW Γ hb D s y) *
          (timeMean β 0 ⁻¹' S).indicator (fun w => Real.exp (siteExponent hb D s y w)) x := by
    by_cases e : x ∈ timeMean β 0 ⁻¹' S
    · rw [indicator_of_mem e, indicator_of_mem e,fieldRatio,mul_left_comm,← Real.exp_add,
        site_exponent,site_exponent]
      congr 2
      ring
    simp [e]
  simp_rw [b]
  rw [integral_const_mul,integral_indicator a]
  have h : 0 < cavityW Γ hb D s u := expo_pos (p u)
  unfold cavityW at *
  field_simp

def vanishingLikelihood (ν μ : Measure ℝ) : Prop :=
  ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F Set.univ ∧
    Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) ∧
    ∀ S : Set ℝ, MeasurableSet S → ν.real S = ∫ t in S, F t ∂μ

theorem analytic_likelihood_unique {μ : Measure ℝ} [IsFiniteMeasure μ]
    (m : μ.support = Set.Icc (-1:ℝ) 1) {F G : ℝ → ℝ}
    (a : AnalyticOnNhd ℝ F Set.univ) (b : AnalyticOnNhd ℝ G Set.univ)
    (e : ∀ S : Set ℝ, MeasurableSet S → (∫ t in S, F t ∂μ) = ∫ t in S, G t ∂μ) :
    F = G := by
  have cf : Continuous F := continuousOn_univ.mp a.continuousOn
  have cg : Continuous G := continuousOn_univ.mp b.continuousOn
  have j {H : ℝ → ℝ} (c : Continuous H) : Integrable H μ := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn c.continuousOn
    refine Integrable.of_bound c.aestronglyMeasurable C ?_
    filter_upwards [Measure.support_mem_ae (μ:=μ)] with t ht
    exact hC t (m ▸ ht)
  have r := ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (j cf).integrableOn) (fun _ _ _ => (j cg).integrableOn) (fun S h _ => e S h)
  have u := Measure.support_subset_of_isClosed (isClosed_eq cf cg) r
  rw [m] at u
  have v : F =ᶠ[𝓝 0] G :=
    Filter.mem_of_superset (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)) u
  exact funext fun t => a.eqOn_of_preconnected_of_eventuallyEq b isPreconnected_univ
    (Set.mem_univ 0) v (Set.mem_univ t)

theorem ratio_two_tails {a b : ℝ} (ha : 0 < a) {F : ℝ → ℝ}
    (r : ∀ t, F t = a * Real.exp (b*t))
    (p : Tendsto F atTop (𝓝 0)) (q : Tendsto F atBot (𝓝 0)) : False := by
  obtain ⟨t,h,g⟩ := ((p.eventually (gt_mem_nhds ha)).and
    ((q.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds ha))).exists
  change F t < a at h
  change F (-t) < a at g
  have z (x : ℝ) (hx : F x < a) : b*x < 0 := by
    rw [r, mul_lt_iff_lt_one_right ha, Real.exp_lt_one_iff] at hx
    exact hx
  linarith [z t h,z (-t) g]

theorem thermal_no_two_tails (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (s u y : ℝ) :
    ¬ vanishingLikelihood (meanThermal Γ hb D s y) (meanThermal Γ hb D s u) := by
  rintro ⟨F,a,p,q,e⟩
  have := free_prob hg.le hb 1
  have h (z : ℝ) : 0 < cavityW Γ hb D s z := expo_pos (spin_bounded ..)
  have hμ : IsProbabilityMeasure (thermalTilt Γ hb D s u) := by
    rw [thermal_identification hg.le];exact conditional_prob hg.le hb _ _ _
  have : IsFiniteMeasure (meanThermal Γ hb D s u) := by unfold meanThermal;infer_instance
  have b : AnalyticOnNhd ℝ (fieldRatio Γ hb D s u y) Set.univ := by
    intro t _
    exact analyticAt_const.mul (analyticAt_const.mul analyticAt_id).rexp'
  have r := analytic_likelihood_unique (μ:=meanThermal Γ hb D s u) (thermal_full_support hg hb D s u)
    a b (fun S hS => (e S hS).symm.trans (field_ratio_identity hg.le hb D s u y hS))
  exact ratio_two_tails (b:=y-u) (div_pos (h u) (h y)) (fun t => congrFun r t) p q


theorem continuation_obstruction (hg : 0 < Γ) (hb : 0 < β)
    {α : Measure ↥Band} [IsProbabilityMeasure α]
    (h : continuationHit hg.le hb D s α) :
    ∃ (forward : ℝ → ProbabilityMeasure ℝ) (L : Kernel ℝ (History 1)),
      actualForward hg.le hb ((β^2/2) • D) α forward ∧ IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hg.le hb ((β^2/2) • D) α s L ∧
      ∀ᵐ u ∂(forward s).toMeasure,
        ¬ vanishingLikelihood ((L u).map (timeMean β 0)) (meanThermal Γ hb D s u) := by
  obtain ⟨f,L,b,c,d,e⟩ := h
  refine ⟨f,L,b,c,d,?_⟩
  filter_upwards [e] with u k
  obtain ⟨y,r⟩ := k
  rw [← r]
  exact thermal_no_two_tails hg hb D s u y

-- REPORTS
end SK
end
end
#check SK.field_ratio_cont
#print axioms SK.field_ratio_cont
#check SK.thermal_reweight
#print axioms SK.thermal_reweight
#check SK.field_ratio_identity
#print axioms SK.field_ratio_identity
#check SK.analytic_likelihood_unique
#print axioms SK.analytic_likelihood_unique
#check SK.ratio_two_tails
#print axioms SK.ratio_two_tails
#check SK.thermal_no_two_tails
#print axioms SK.thermal_no_two_tails
#check SK.continuation_obstruction
#print axioms SK.continuation_obstruction
