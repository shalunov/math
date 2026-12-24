module
public import PrintedLocalMultiplicity1141
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal MeasureTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u
variable {X : Type u} [large : MeasurableSpace X]

omit large in
def realEvent (A : Set X) : X→ℝ := A.indicator (fun _=>1)

theorem integrable_realEvent (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (hA : @MeasurableSet X large A) :
    Integrable (realEvent A) μ :=
  (integrable_const 1).indicator hA

omit large in
theorem realEvent_nonneg (A : Set X) (x : X) : 0≤realEvent A x :=
  indicator_nonneg (fun _ _=>zero_le_one) _

omit large in
theorem realEvent_le_one (A : Set X) (x : X) : realEvent A x≤1 := by
  classical
  by_cases h : x∈A <;> simp [realEvent,h]

omit large in
theorem realEvent_norm_le_one (A : Set X) (x : X) : ‖realEvent A x‖≤1 := by
  rw [Real.norm_of_nonneg (realEvent_nonneg A x)]
  exact realEvent_le_one A x

omit large in
theorem stronglyMeasurable_realEvent {m : MeasurableSpace X} {A : Set X}
    (hA : @MeasurableSet X m A) : StronglyMeasurable[m] (realEvent A) :=
  stronglyMeasurable_const.indicator hA

theorem condExp_realEvent_norm_le_one (μ : Measure X) [IsFiniteMeasure μ]
    {m : MeasurableSpace X} (hm : m≤large) {A : Set X} (hA : @MeasurableSet X large A) :
    ∀ᵐ x∂μ,‖(μ[realEvent A|m]) x‖≤1 := by
  let _ : MeasurableSpace X := large
  have h := integrable_realEvent μ hA
  have h0 : 0≤ᵐ[μ] μ[realEvent A|m] := condExp_nonneg (Eventually.of_forall (realEvent_nonneg A))
  have h1 : μ[realEvent A|m]≤ᵐ[μ] (1 : X→ℝ) := by
    change μ[realEvent A|m]≤ᵐ[μ] (fun _ => (1:ℝ))
    rw [← condExp_const (μ:=μ) hm (1:ℝ)]
    exact condExp_mono h (integrable_const 1) (Eventually.of_forall (realEvent_le_one A))
  filter_upwards [h0,h1] with x hx hy
  rwa [Real.norm_of_nonneg hx]

theorem bounded_condExp_pairing (μ : Measure X) [IsFiniteMeasure μ] {m : MeasurableSpace X}
    (hm : m≤large) {a b : X→ℝ} (ha : StronglyMeasurable[m] a) (hb : Integrable b μ)
    (hbound : ∀ᵐ x∂μ, ‖a x‖≤1) :
    (∫ x, a x*b x ∂μ) = ∫ x, a x*(μ[b|m]) x ∂μ := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm ha hb 1 hbound
  exact (integral_condExp (μ:=μ) (f:=a*b) hm).symm.trans (integral_congr_ae e)

theorem setIntegral_realEvent_pair (μ : Measure X) (A : Set X) (hA : @MeasurableSet X large A)
    (a : X→ℝ) :
    (∫ x in A, a x ∂μ)=∫ x, a x*realEvent A x ∂μ := by
  rw [← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x∈A <;> simp [realEvent,h]

/-- A π-system's conditional event readings determine its intermediate
field once the π-system generates the outer field modulo the finite law. -/
theorem intermediate_conditional_trace (μ : Measure X) [IsFiniteMeasure μ]
    {m v : MeasurableSpace X} (hmv : m≤v) (hv : v≤large)
    (P : Set (Set X)) (hP : IsPiSystem P) (hU : univ∈P)
    (mP : ∀ A∈P,@MeasurableSet X large A)
    (trace : ∀ A : Set X,@MeasurableSet X large A→
      ∃ B : Set X,@MeasurableSet X (MeasurableSpace.generateFrom P) B ∧ A=ᵐ[μ] B)
    (read : ∀ A∈P,∃ w : X→ℝ,StronglyMeasurable[m] w ∧ w=ᵐ[μ] μ[realEvent A|v]) :
    ∀ A : Set X,@MeasurableSet X v A→∃ B : Set X,@MeasurableSet X m B ∧ A=ᵐ[μ] B := by
  classical
  let _ : MeasurableSpace X := large
  let vML := hmv.trans hv
  intro A mA
  let a := realEvent A
  let b := μ[a|m]
  have sa : StronglyMeasurable[v] a := stronglyMeasurable_realEvent mA
  have sb : StronglyMeasurable[m] b := stronglyMeasurable_condExp
  have ia : Integrable a μ := integrable_realEvent μ (hv _ mA)
  have ib : Integrable b μ := integrable_condExp
  have ba : ∀ᵐ x∂μ,‖a x‖≤1 := Eventually.of_forall (realEvent_norm_le_one A)
  have bb : ∀ᵐ x∂μ,‖b x‖≤1 := condExp_realEvent_norm_le_one μ vML (hv _ mA)
  have hbasic (L : Set X) (hL : L∈P) :
      (∫ x in L, a x ∂μ)=∫ x in L, b x ∂μ := by
    let c := realEvent L
    have ic := integrable_realEvent μ (mP _ hL)
    obtain ⟨w,sw,ew⟩ := read L hL
    have bw : ∀ᵐ x∂μ,‖w x‖≤1 := by
      filter_upwards [ew,condExp_realEvent_norm_le_one μ hv (mP _ hL)] with x hx hb
      rw [hx]
      exact hb
    have eq1 : (∫ x, a x*c x ∂μ)=∫ x, a x*w x ∂μ :=
      (bounded_condExp_pairing μ hv sa ic ba).trans
        (integral_congr_ae (ew.symm.mono fun x h=>congrArg (fun s=>a x*s) h))
    have eq2 : (∫ x, b x*c x ∂μ)=∫ x, b x*w x ∂μ :=
      (bounded_condExp_pairing μ hv (sb.mono hmv) ic bb).trans
        (integral_congr_ae (ew.symm.mono fun x h=>congrArg (fun s=>b x*s) h))
    have eq3 : (∫ x, a x*w x ∂μ)=∫ x, b x*w x ∂μ := by
      simpa only [mul_comm] using bounded_condExp_pairing μ vML sw ia bw
    rw [setIntegral_realEvent_pair μ L (mP _ hL) a,setIntegral_realEvent_pair μ L (mP _ hL) b]
    exact eq1.trans (eq3.trans eq2.symm)
  have gLe : MeasurableSpace.generateFrom P≤large := MeasurableSpace.generateFrom_le mP
  have hg (L : Set X) (hl : @MeasurableSet X (MeasurableSpace.generateFrom P) L) :
      (∫ x in L, a x ∂μ)=∫ x in L, b x ∂μ := by
    apply MeasurableSpace.induction_on_inter (m:=MeasurableSpace.generateFrom P)
      (C:=fun L _=> (∫ x in L, a x ∂μ)=∫ x in L, b x ∂μ) rfl hP ?_ hbasic ?_ ?_ L hl
    · simp
    · intro L mL hL
      rw [setIntegral_compl (gLe _ mL) ia,setIntegral_compl (gLe _ mL) ib,hL]
      have total : (∫ x, a x ∂μ)=∫ x, b x ∂μ := by
        simpa only [setIntegral_univ] using hbasic univ hU
      rw [total]
    · intro L hD mL hL
      rw [integral_iUnion (fun i=>gLe _ (mL i)) hD ia.integrableOn,
        integral_iUnion (fun i=>gLe _ (mL i)) hD ib.integrableOn]
      exact tsum_congr hL
  have all (L : Set X) (mL : MeasurableSet L) : (∫ x in L, a x ∂μ)=∫ x in L, b x ∂μ := by
    obtain ⟨K,mK,hK⟩ := trace L mL
    rw [setIntegral_congr_set hK,setIntegral_congr_set hK]
    exact hg K mK
  have e : a=ᵐ[μ] b := ae_eq_of_forall_setIntegral_eq_of_sigmaFinite'
    (m:=large) (m0:=large) le_rfl (fun _ _ _=>ia.integrableOn) (fun _ _ _=>ib.integrableOn)
    (fun L hL _=>all L hL) (sa.mono hv).aestronglyMeasurable (sb.mono vML).aestronglyMeasurable
  refine ⟨{x | 1/2 < b x},?_,?_⟩
  · let _ : MeasurableSpace X := m
    exact measurableSet_lt measurable_const sb.measurable
  filter_upwards [e] with x hx
  apply propext
  rw [← hx]
  by_cases h : x∈A
  · norm_num [a,realEvent,h]
  · simp [a,realEvent,h]

#print axioms bounded_condExp_pairing
#print axioms intermediate_conditional_trace
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
