module
public import IUPrintedEntropyLogDirectionStock
public import IUPrintedEntropyPrimalAttainmentStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

def entropyDirection {ε : ℝ} (a b : EntropyL1 π) (x : X) : ℝ :=
  (b x-a x)/(a x+ε)

omit [IsProbabilityMeasure π] in
theorem entropyDirection_aemeasurable {ε : ℝ} (a b : EntropyL1 π) :
    AEMeasurable (entropyDirection π (ε:=ε) a b) π := by
  unfold entropyDirection
  exact ((Lp.aestronglyMeasurable b).aemeasurable.sub (Lp.aestronglyMeasurable a).aemeasurable).div
    ((Lp.aestronglyMeasurable a).aemeasurable.add_const ε)

theorem entropyDirection_ae_bounds {ε : ℝ} (hε : 0<ε) {a b : EntropyL1 π}
    (ha : a∈entropyUnitInterval π) (hb : b∈entropyUnitInterval π) :
    ∀ᵐ x ∂π, -1 ≤ entropyDirection π (ε:=ε) a b x ∧
      |entropyDirection π (ε:=ε) a b x| ≤ ε⁻¹ := by
  filter_upwards [(entropyUnitInterval_iff π a).mp ha,(entropyUnitInterval_iff π b).mp hb]
    with x hx hy
  have hden : 0<a x+ε := by linarith [hx.1]
  have hdiff : |b x-a x|≤1 :=
    abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩
  unfold entropyDirection
  refine ⟨(le_div_iff₀ hden).mpr (by linarith [hy.1]),?_⟩
  rw [abs_div,abs_of_pos hden,← one_div]
  exact (div_le_div_of_nonneg_right hdiff hden.le).trans
    (div_le_div_of_nonneg_left zero_le_one hε (by linarith [hx.1]))

/-- Directional minimum test for the exact smooth regularization on the
actual closed hull. The proof takes a dominated sequence of finite quotients,
not a borrowed differentiability premise. -/
theorem regularizedMin_direction_nonpositive {ε : ℝ} (hε : 0<ε)
    {I : Set {s : Set X // MeasurableSet s}} {a b : EntropyL1 π}
    (ha : a∈entropyClosedHull π I) (hb : b∈entropyClosedHull π I)
    (hMin : ∀ c∈entropyClosedHull π I, regularizedLogIntegral π ε a ≤ regularizedLogIntegral π ε c) :
    ∫ x, entropyDirection π (ε:=ε) a b x ∂π ≤ 0 := by
  let r := entropyDirection π (ε:=ε) a b
  let t := logDirectionStep
  let u (n : ℕ) : EntropyL1 π := (1-t n) • a+t n • b
  let q (n : ℕ) (x : X) : ℝ := logDirectionQuotient (t n) (r x)
  have ut (n : ℕ) : u n∈entropyClosedHull π I := by
    exact (entropyClosedHull_convex π I) ha hb
      (by have h := logDirectionStep_le_half n; dsimp only [t]; linarith)
      (logDirectionStep_pos n).le (by ring)
  have hau := entropyClosedHull_subset_unit π I ha
  have hbu := entropyClosedHull_subset_unit π I hb
  have hu (n : ℕ) := entropyClosedHull_subset_unit π I (ut n)
  have rMeas : AEMeasurable r π := entropyDirection_aemeasurable π a b
  have rBounds := entropyDirection_ae_bounds π hε hau hbu
  have qMeas (n : ℕ) : AEStronglyMeasurable (q n) π := by
    have h : Measurable (logDirectionQuotient (t n)) := by unfold logDirectionQuotient; fun_prop
    exact (h.comp_aemeasurable rMeas).aestronglyMeasurable
  have qBound (n : ℕ) : ∀ᵐ x ∂π, ‖q n x‖ ≤ (2*ε⁻¹ : ℝ) := by
    filter_upwards [rBounds] with x hx
    rw [Real.norm_eq_abs]
    exact logDirectionQuotient_bound (logDirectionStep_pos n) (logDirectionStep_le_half n)
      hx.1 (inv_nonneg.mpr hε.le) hx.2
  have qTendsto : ∀ᵐ x ∂π, Tendsto (fun n=>q n x) atTop (𝓝 (r x)) :=
    rBounds.mono fun _ hx=>logDirectionQuotient_tendsto hx.1
  have hLim : Tendsto (fun n => ∫ x, q n x ∂π) atTop (𝓝 (∫ x, r x ∂π)) :=
    tendsto_integral_of_dominated_convergence _ qMeas (integrable_const _) qBound qTendsto
  apply le_of_tendsto hLim
  refine Eventually.of_forall fun n => ?_
  have qEq : q n =ᵐ[π] fun x =>
      (regularizedLogLoss ε (a x)-regularizedLogLoss ε (u n x))/t n := by
    filter_upwards [(entropyUnitInterval_iff π a).mp hau,(entropyUnitInterval_iff π (u n)).mp (hu n),
      Lp.coeFn_add ((1-t n) • a) (t n • b),Lp.coeFn_smul (1-t n) a,Lp.coeFn_smul (t n) b]
      with x hax hux hSum hA hB
    have hden : 0<a x+ε := by linarith [hax.1]
    have htop : 0<u n x+ε := by linarith [hux.1]
    have e : 1+t n*r x = (u n x+ε)/(a x+ε) := by
      change 1+t n*((b x-a x)/(a x+ε)) = _
      unfold u
      rw [hSum,Pi.add_apply,hA,hB,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      field_simp [hden.ne']; ring
    change Real.log (1+t n*r x)/t n = _
    rw [e,Real.log_div htop.ne' hden.ne']
    unfold regularizedLogLoss
    congr 1
    ring
  rw [integral_congr_ae qEq,integral_div,integral_sub (regularizedLogLoss_integrable π hε hau)
    (regularizedLogLoss_integrable π hε (hu n))]
  change (regularizedLogIntegral π ε a - regularizedLogIntegral π ε (u n))/t n ≤ 0
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hMin _ (ut n))) (logDirectionStep_pos n).le

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.regularizedMin_direction_nonpositive
