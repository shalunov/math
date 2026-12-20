module
public import DLRKernel


/-! BridgeLaw -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}
variable [IsProbabilityMeasure μ]

theorem bridgeIntP : Integrable zeroBath := by
  exact integrable_zero _ _ _
theorem bridgeActP (T : ℝ) (z y : PathP) : lineActP T 0 zeroBath z y = 0 := by
  simp [lineActP,meshFn,zeroBath,exteriorP]
theorem bridgeNormP (μ : Measure PathP) (T : ℝ) (z : PathP) :
    normP μ T 0 zeroBath z = μ.real (pinSetP T z) := by
  rw [← integral_indicator_one (s:=pinSetP T z) (pinMeas T (bitP z (-T)) (bitP z T)) (μ:=μ)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases v : y ∈ pinSetP T z
  · rw [wtOnP _ _ v,bridgeActP,Real.exp_zero,Set.indicator_of_mem v];rfl
  · rw [wtOffP _ _ v,Set.indicator_of_notMem v]

def bridgeDensP (μ : Measure PathP) (T : ℝ) (p : TwinsP) :=
  lineWtP T 0 zeroBath p.1 p.2 / normP μ T 0 zeroBath p.1

theorem bridgeMassP (a : 0 < Γ) (p : RateP Γ μ) (t : 0 < T) (y : PathP) :
    (∫ x, bridgeDensP μ T (y,x) ∂μ) = 1 := by
  simp only [bridgeDensP,integral_div]
  exact div_self (normPosP proofGridP a zero_spectral bridgeIntP p t 0 y).ne'

theorem bridgeMeasP (T : ℝ) : Measurable (bridgeDensP μ T) :=
  (wtMeas proofGridP zero_spectral bridgeIntP T 0).div
    ((normMeasP zero_spectral bridgeIntP T 0).comp measurable_fst)

theorem bridgeProdP (a : 0 < Γ) (p : RateP Γ μ) (t : 0 < T) :
    Integrable (bridgeDensP μ T) (μ.prod μ) := by
  rw [integrable_prod_iff (bridgeMeasP _).aestronglyMeasurable]
  have nn (z) : 0 ≤ bridgeDensP μ T z := div_nonneg (wtNN _ _ _ _ _)
    (normPosP proofGridP a zero_spectral bridgeIntP p t _ _).le
  constructor
  · exact ae_of_all _ fun y => (wtInt (μ:=μ) proofGridP zero_spectral bridgeIntP T 0 y).div_const
      (normP μ T 0 zeroBath y)
  · simp only [Real.norm_eq_abs,abs_of_nonneg (nn _),bridgeMassP a p t]
    exact integrable_const _

theorem bridgeOffP (μ : Measure PathP) (T : ℝ) (q : TwinsP) (e : q ∉ agreeP T) :
    bridgeDensP μ T q = 0 := by
  have k : q.2 ∉ pinSetP T q.1 := fun v => e ⟨v.1.symm,v.2.symm⟩
  rw [bridgeDensP,wtOffP _ _ k,zero_div]

theorem bridgeSwitchP (μ : Measure PathP) (T : ℝ) (q : TwinsP) (e : q ∈ agreeP T) :
    bridgeDensP μ T (switchP T q) = bridgeDensP μ T q := by
  have k : q.2 ∈ pinSetP T q.1 := ⟨e.1.symm,e.2.symm⟩
  have j := (switchAgreeP T q).mpr e
  have v : (switchP T q).2 ∈ pinSetP T (switchP T q).1 := ⟨j.1.symm,j.2.symm⟩
  rw [bridgeDensP,bridgeDensP,wtOnP _ _ k,wtOnP _ _ v,bridgeActP,bridgeActP]
  rw [show normP μ T 0 zeroBath (switchP T q).1 = normP μ T 0 zeroBath q.1 from
    normLocalP _ _ _ _ _ _ (glueOutside _ _ _ k)]

end Marked
end
end

/-! FreeDLR -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {Γ h T M τ : ℝ} {K : ℝ → ℝ} {μ ν : Measure PathP}
variable {S : ℝ}
variable [IsProbabilityMeasure μ]

/-- Disintegration of the free law, proved from the Poisson past-increment rule. -/
theorem freeDLRP (a : 0 < Γ) (p : RateP Γ μ) : DLRP Γ 0 zeroBath μ μ := by
  refine ⟨p,?_⟩
  intro T t f m b
  let w := bridgeDensP μ T
  have l := bridgeProdP a p t
  let F := fun q : TwinsP => f q.1
  have k : Measurable F := m.comp measurable_fst
  have d (q) : ‖F q‖ ≤ 1 := by rw [Real.norm_eq_abs];exact b _
  have j := l.mul_bdd k.aestronglyMeasurable (ae_of_all _ d)
  have r := l.mul_bdd (k.comp (switchMeasP T)).aestronglyMeasurable
    (ae_of_all _ fun q => d (switchP T q))
  have lift (g : TwinsP → ℝ) : (∫ q, w q * g q ∂equalLawP μ T) =
      ∫ q, w q * g q ∂μ.prod μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q e => by
      rw [show w q = 0 from bridgeOffP _ _ _ e,zero_mul]
  calc
    _ = ∫ q, w q * F q ∂μ.prod μ := by
      rw [integral_prod _ j]
      apply integral_congr_ae
      filter_upwards with y
      change f y = ∫ x, bridgeDensP μ T (y,x) * f y ∂μ
      rw [integral_mul_const,bridgeMassP a p t,one_mul]
    _ = ∫ q, w q * F q ∂equalLawP μ T := (lift _).symm
    _ = ∫ q, w (switchP T q) * F (switchP T q) ∂equalLawP μ T := by
      have u := integral_map (μ:=equalLawP μ T) (switchMeasP T).aemeasurable (f:=fun q => w q * F q)
        (((bridgeMeasP T).mul k).aestronglyMeasurable)
      rw [freeExchangeP p] at u
      exact u
    _ = ∫ q, w q * (F ∘ switchP T) q ∂equalLawP μ T := by
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ q ∂equalLawP μ T, q ∈ agreeP T from
        ae_restrict_mem (agreeMeasP T)] with q e
      rw [show w (switchP T q) = w q from bridgeSwitchP μ T q e]
      rfl
    _ = ∫ q, w q * (F ∘ switchP T) q ∂μ.prod μ := lift _
    _ = _ := by
      rw [integral_prod _ r]
      apply integral_congr_ae
      filter_upwards with y
      simp only [F,Function.comp_apply,bridgeDensP,div_mul_eq_mul_div,integral_div,switchP,condP]

theorem freeConditionalP (a : 0 < Γ) (p : RateP Γ μ) (t : 0 < T)
    {b f : PathP → ℝ} (o : OutsideP T b)
    (bm : Measurable b) (bb : ∀ y, |b y| ≤ 1) (fm : Measurable f) (fb : ∀ y, |f y| ≤ 1) :
    (∫ z, b z * f z ∂μ) = ∫ z, b z * (∫ y, f y ∂kernelP μ T 0 zeroBath z) ∂μ := by
  simp_rw [kernelTestP a p zero_spectral bridgeIntP t 0 _ fm]
  exact dlrOutsideP (freeDLRP a p) t o bm bb fm fb

end Marked
end
end


#check Marked.bridgeIntP
#print axioms Marked.bridgeIntP
#check Marked.bridgeActP
#print axioms Marked.bridgeActP
#check Marked.bridgeNormP
#print axioms Marked.bridgeNormP
#check Marked.bridgeMassP
#print axioms Marked.bridgeMassP
#check Marked.bridgeMeasP
#print axioms Marked.bridgeMeasP
#check Marked.bridgeProdP
#print axioms Marked.bridgeProdP
#check Marked.bridgeOffP
#print axioms Marked.bridgeOffP
#check Marked.bridgeSwitchP
#print axioms Marked.bridgeSwitchP
#check Marked.freeDLRP
#print axioms Marked.freeDLRP
#check Marked.freeConditionalP
#print axioms Marked.freeConditionalP
