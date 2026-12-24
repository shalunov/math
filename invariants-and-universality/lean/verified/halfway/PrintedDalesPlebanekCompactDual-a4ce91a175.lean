
import PrintedCorsonBanachEmbeddingExclusion
import PrintedCompactBanachMaharamMonotonicity
import CompleteEventTraceLpLatticeEquivalence
import PrintedSignedAtomTransport
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import OriginalFibreMaharamRecovered
import OrdinaryJoin
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Group.InfiniteSum
import LocalMultiplicityIntegrated
import MeasureGeometry
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1100000
variable {X K : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [MeasurableSpace X] [BorelSpace X] [RCLike K]

def compactDualPhase (z : K) : K :=
  (starRingEnd K) z / ((‖z‖ : ℝ) : K)

theorem compactDualPhase_measurable [SecondCountableTopology K] : Measurable (compactDualPhase : K→K) :=
  (RCLike.continuous_conj (K:=K)).measurable.div
    ((RCLike.continuous_ofReal (K:=K)).measurable.comp continuous_norm.measurable)

theorem compactDualPhase_norm_le (z : K) : ‖compactDualPhase z‖≤1 := by
  rw [compactDualPhase,norm_div,RCLike.norm_conj,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  by_cases hz : ‖z‖=0
  · simp [hz]
  · rw [div_self hz]

theorem compactDualPhase_mul (z : K) :
    z * compactDualPhase z = (‖z‖ : K) := by
  by_cases hz : z=0
  · simp [hz]
  · have h : ((‖z‖ : ℝ) : K)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
    rw [compactDualPhase,←mul_div_assoc,RCLike.mul_conj]
    exact (div_eq_iff h).2 (by rw [pow_two])

def compactDualClip (z : K) : K :=
  z / ((max 1 ‖z‖ : ℝ) : K)

theorem compactDualClip_continuous : Continuous (compactDualClip : K→K) := by
  refine continuous_id.div (RCLike.continuous_ofReal.comp (continuous_const.max continuous_norm)) ?_
  intro z
  have h : (max 1 ‖z‖ : ℝ)>0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact_mod_cast h.ne'

theorem compactDualClip_norm_le (z : K) : ‖compactDualClip z‖≤1 := by
  have h : (max 1 ‖z‖ : ℝ)>0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [compactDualClip,norm_div,RCLike.norm_ofReal,abs_of_pos h,div_le_iff₀ h,one_mul]
  exact le_max_right _ _

theorem compactDualClip_of_norm_le {z : K} (h : ‖z‖≤1) : compactDualClip z=z := by
  simp [compactDualClip,max_eq_left h]

def compactDualClippedTest (g : C(X,K)) : C(X,K) :=
  ⟨fun x=>compactDualClip (g x),compactDualClip_continuous.comp g.continuous⟩

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem compactDualClippedTest_norm_le (g : C(X,K)) : ‖compactDualClippedTest g‖≤1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 (fun x=>compactDualClip_norm_le (g x))

/-- Continuous unit-ball tests approximate an arbitrary measurable
unit-ball test almost everywhere, without metrizability of the
compact domain. -/
theorem compactDual_unit_test_approximation [SecondCountableTopology K]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (p : X→K) (hP : AEStronglyMeasurable p μ)
    (hp : ∀ᵐ x∂μ,‖p x‖≤1) :
    ∃ G : ℕ→C(X,K), (∀ n,‖G n‖≤1) ∧
      ∀ᵐ x∂μ,Tendsto (fun n=>G n x) atTop (𝓝 (p x)) := by
  let mP : MemLp p 1 μ := MemLp.of_bound hP 1 hp
  let P := mP.toLp p
  let T := ContinuousMap.toLp (E:=K) 1 μ K
  have hD : DenseRange T := ContinuousMap.toLp_denseRange K μ K (by simp)
  obtain ⟨w,hw,hwP⟩ := mem_closure_iff_seq_limit.mp (hD P)
  choose g hg using hw
  have ht : Tendsto (fun n=>T (g n)) atTop (𝓝 P) := by
    simpa only [hg] using hwP
  obtain ⟨s,_,hS⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hgAE : ∀ᵐ x∂μ, ∀ n,(T (g n) : X→K) x=g n x :=
    eventually_countable_forall.mpr fun n=>ContinuousMap.coeFn_toLp (p:=1) (μ:=μ) (g n)
  have hLim : ∀ᵐ x∂μ,Tendsto (fun n=>g (s n) x) atTop (𝓝 (p x)) := by
    filter_upwards [hgAE,hS,mP.coeFn_toLp] with x ha hb hc
    have hcc : P x=p x := hc
    rwa [hcc,show (fun n=>(T (g (s n)) : X→K) x)=(fun n=>g (s n) x) from funext (fun n=>ha (s n))] at hb
  let G (n : ℕ) := compactDualClippedTest (g (s n))
  refine ⟨G,fun n=>compactDualClippedTest_norm_le _,?_⟩
  filter_upwards [hLim,hp] with x hx hpx
  have hx' := (compactDualClip_continuous.tendsto (p x)).comp hx
  change Tendsto (fun n=>G n x) atTop (𝓝 (compactDualClip (p x))) at hx'
  rwa [compactDualClip_of_norm_le hpx] at hx'

/-- For an actual density representation on a finite Radon compact
Hausdorff space, the dual operator norm equals the full L¹ norm.
The lower bound approximates the exact pointwise phase by
continuous tests, and clips their values into the scalar unit ball. -/
theorem compactDual_norm_eq_integral_density [SecondCountableTopology K]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (Λ : C(X,K)→L[K] K) (d : X→K) (hd : Integrable d μ)
    (he : ∀ f : C(X,K),Λ f=∫ x,d x * f x ∂μ) :
    ‖Λ‖=∫ x,‖d x‖∂μ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _=>norm_nonneg _)) fun f=>?_
    rw [he f]
    have hm (x : X) : ‖d x * f x‖≤‖d x‖*‖f‖ :=
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _))
    exact (norm_integral_le_of_norm_le (hd.norm.mul_const ‖f‖) (.of_forall hm)).trans_eq
      (integral_mul_const _ _)
  · let p (x : X) : K := compactDualPhase (d x)
    have hP : AEStronglyMeasurable p μ :=
      (compactDualPhase_measurable.comp_aemeasurable hd.aemeasurable).aestronglyMeasurable
    obtain ⟨G,hG,hLim⟩ := compactDual_unit_test_approximation μ p hP
      (.of_forall (fun x=>compactDualPhase_norm_le (d x)))
    have lim : Tendsto (fun n=>Λ (G n)) atTop (𝓝 (∫ x,d x * p x ∂μ)) := by
      simp_rw [he]
      apply tendsto_integral_of_dominated_convergence (fun x=>‖d x‖)
      · exact fun n=>hd.aestronglyMeasurable.mul (G n).continuous.aestronglyMeasurable
      · exact hd.norm
      · exact fun n=>.of_forall fun x=>by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm _ _).trans (hG n))
      · filter_upwards [hLim] with x hx
        exact tendsto_const_nhds.mul hx
    have hEnd : (∫ x,d x * p x ∂μ) = ((∫ x,‖d x‖∂μ : ℝ) : K) := by
      simp_rw [show ∀ x,d x * p x = (‖d x‖ : K) from fun x=>compactDualPhase_mul (d x),integral_ofReal]
    rw [hEnd] at lim
    have hh : ‖((∫ x,‖d x‖∂μ : ℝ) : K)‖≤‖Λ‖ :=
      le_of_tendsto' (continuous_norm.tendsto _ |>.comp lim) fun n=>
        (Λ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hG n))
    rwa [RCLike.norm_ofReal,abs_of_nonneg (integral_nonneg fun _=>norm_nonneg _)] at hh

#print axioms compactDual_norm_eq_integral_density
/-- One physical Radon band as a linear subspace of the actual
dual. No abstract L¹ representation theorem is assumed. -/
def compactRadonDensityCLM (μ : Measure X) (d : Lp K 1 μ) : C(X,K)→L[K] K := by
  have int (g : C(X,K)) : Integrable (fun x=>d x*g x) μ :=
    (L1.integrable_coeFn d).mul_bdd g.continuous.aestronglyMeasurable
      (.of_forall (ContinuousMap.norm_coe_le_norm g))
  let L : C(X,K)→ₗ[K] K :=
    { toFun := fun g=>∫ x,d x*g x∂μ
      map_add' := by
        intro f g
        change (∫ x,d x*(f x+g x)∂μ)=(∫ x,d x*f x∂μ)+(∫ x,d x*g x∂μ)
        simp_rw [mul_add]
        exact integral_add (int f) (int g)
      map_smul' := by
        intro r f
        change (∫ x,d x*(r*f x)∂μ)=r*(∫ x,d x*f x∂μ)
        simp_rw [mul_left_comm (d _) r]
        exact integral_const_mul r _ }
  refine L.mkContinuous ‖d‖ fun g=>?_
  change ‖∫ x,d x*g x∂μ‖≤‖d‖*‖g‖
  have hm (x : X) : ‖d x*g x‖≤‖d x‖*‖g‖ :=
    (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g x) (norm_nonneg _))
  exact (norm_integral_le_of_norm_le ((L1.integrable_coeFn d).norm.mul_const ‖g‖) (.of_forall hm)).trans_eq
    (by rw [L1.norm_eq_integral_norm,←integral_mul_const])

omit [T2Space X] in
theorem compactRadonDensityCLM_apply (μ : Measure X) (d : Lp K 1 μ) (g : C(X,K)) :
    compactRadonDensityCLM μ d g=∫ x,d x*g x∂μ := rfl

def compactRadonDensityIsometry [SecondCountableTopology K] (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    Lp K 1 μ →ₗᵢ[K] (C(X,K)→L[K] K) where
  toFun := compactRadonDensityCLM μ
  map_add' f g := by
    ext v
    change compactRadonDensityCLM μ (f+g) v=compactRadonDensityCLM μ f v+compactRadonDensityCLM μ g v
    simp only [compactRadonDensityCLM_apply]
    have hm : ∀ᵐ x∂μ, ((f+g : Lp K 1 μ) : X→K) x*v x=f x*v x+g x*v x := by
      filter_upwards [Lp.coeFn_add f g] with x hx
      rw [hx]
      exact add_mul _ _ _
    rw [integral_congr_ae hm]
    exact integral_add
      ((L1.integrable_coeFn f).mul_bdd v.continuous.aestronglyMeasurable
        (.of_forall (ContinuousMap.norm_coe_le_norm v)))
      ((L1.integrable_coeFn g).mul_bdd v.continuous.aestronglyMeasurable
        (.of_forall (ContinuousMap.norm_coe_le_norm v)))
  map_smul' c f := by
    ext v
    change compactRadonDensityCLM μ (c • f) v=c • compactRadonDensityCLM μ f v
    simp only [compactRadonDensityCLM_apply]
    have hm : ∀ᵐ x∂μ, ((c • f : Lp K 1 μ) : X→K) x*v x=c*(f x*v x) := by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx]
      exact mul_assoc _ _ _
    rw [integral_congr_ae hm,integral_const_mul]
    rfl
  norm_map' d := by
    change ‖compactRadonDensityCLM μ d‖=‖d‖
    rw [compactDual_norm_eq_integral_density μ (compactRadonDensityCLM μ d) d
      (L1.integrable_coeFn d) (compactRadonDensityCLM_apply μ d),
      L1.norm_eq_integral_norm]

#print axioms compactRadonDensityIsometry
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 800000
variable {X K : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [MeasurableSpace X] [BorelSpace X] [RCLike K]

def compactTestForget : C_c(X,ℝ) →ₗ[ℝ] C(X,ℝ) where
  toFun := CompactlySupportedContinuousMap.toContinuousMap
  map_add' := fun _ _=>rfl
  map_smul' := fun _ _=>rfl

def componentReadPositive (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) : C_c(X,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    ((1/2 : ℝ) • ((compactDualModulusPositiveLinear Λ).toLinearMap + φ.comp compactTestForget))
    (fun f hf=>by
      change 0≤(1/2 : ℝ) * (realDualModulusLinearFun Λ f.toContinuousMap + φ f.toContinuousMap)
      have hf' : 0≤f.toContinuousMap := hf
      rw [realDualModulusLinearFun_nonnegative Λ f.toContinuousMap hf']
      exact mul_nonneg (by norm_num) (by linarith [neg_abs_le (φ f.toContinuousMap), hφ _ hf']))

def componentReadMeasure (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) : Measure X :=
  RealRMK.rieszMeasure (componentReadPositive Λ φ hφ)

instance componentReadMeasure_regular (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) :
    (componentReadMeasure Λ φ hφ).Regular := by
  unfold componentReadMeasure
  infer_instance

instance componentReadMeasure_finite (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) :
    IsFiniteMeasure (componentReadMeasure Λ φ hφ) :=
  ⟨isCompact_univ.measure_lt_top⟩

theorem componentReadMeasure_integral (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) (f : C_c(X,ℝ)) :
    ∫ x, f x ∂(componentReadMeasure Λ φ hφ) =
      (1/2 : ℝ) * (realDualModulusLinearFun Λ f.toContinuousMap + φ f.toContinuousMap) := by
  rw [componentReadMeasure,RealRMK.integral_rieszMeasure]
  rfl

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem neg_componentReadBound (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) :
    ∀ f, 0≤f → |(-φ) f|≤realDualModulus Λ f := by
  intro f hf
  simpa using hφ f hf

theorem componentReadMeasure_add_neg (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) :
    componentReadMeasure Λ φ hφ + componentReadMeasure Λ (-φ) (neg_componentReadBound Λ φ hφ) =
      realOrComplexDualModulusMeasure Λ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_add_measure f.integrable f.integrable, componentReadMeasure_integral,
    componentReadMeasure_integral,realOrComplexDualModulusMeasure,RealRMK.integral_rieszMeasure]
  change (1/2 : ℝ)*(realDualModulusLinearFun Λ f.toContinuousMap+φ f.toContinuousMap)+
    (1/2 : ℝ)*(realDualModulusLinearFun Λ f.toContinuousMap+-φ f.toContinuousMap) =
      realDualModulusLinearFun Λ f.toContinuousMap
  ring

theorem componentReadMeasure_difference (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) (f : C_c(X,ℝ)) :
    (∫ x, f x ∂(componentReadMeasure Λ φ hφ)) -
      (∫ x, f x ∂(componentReadMeasure Λ (-φ) (neg_componentReadBound Λ φ hφ))) =
      φ f.toContinuousMap := by
  rw [componentReadMeasure_integral,componentReadMeasure_integral,LinearMap.neg_apply]
  ring

theorem componentReadMeasure_le_modulus (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) :
    componentReadMeasure Λ φ hφ ≤ realOrComplexDualModulusMeasure Λ := by
  rw [←componentReadMeasure_add_neg Λ φ hφ]
  exact Measure.le_add_right le_rfl

def compactDualComponentDensity (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) (x : X) : ℝ :=
  ((componentReadMeasure Λ φ hφ).rnDeriv (realOrComplexDualModulusMeasure Λ) x).toReal -
    ((componentReadMeasure Λ (-φ) (neg_componentReadBound Λ φ hφ)).rnDeriv
      (realOrComplexDualModulusMeasure Λ) x).toReal

theorem compactDualComponentDensity_integrable (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) :
    Integrable (compactDualComponentDensity Λ φ hφ) (realOrComplexDualModulusMeasure Λ) := by
  have h (ν : Measure X) [IsFiniteMeasure ν] :
      Integrable (fun x=>(ν.rnDeriv (realOrComplexDualModulusMeasure Λ) x).toReal)
        (realOrComplexDualModulusMeasure Λ) :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  exact (h _).sub (h _)

theorem compactDualComponentDensity_eval (Λ : C(X,K) →L[K] K)
    (φ : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ f, 0≤f → |φ f|≤realDualModulus Λ f) (f : C(X,ℝ)) :
    ∫ x, compactDualComponentDensity Λ φ hφ x * f x ∂(realOrComplexDualModulusMeasure Λ) =
      φ f := by
  let g : C_c(X,ℝ) := ⟨f,HasCompactSupport.of_compactSpace _⟩
  let μ := realOrComplexDualModulusMeasure Λ
  let p := componentReadMeasure Λ φ hφ
  let q := componentReadMeasure Λ (-φ) (neg_componentReadBound Λ φ hφ)
  have hP : p ≪ μ := Measure.absolutelyContinuous_of_le (componentReadMeasure_le_modulus Λ φ hφ)
  have hQ : q ≪ μ :=
    Measure.absolutelyContinuous_of_le (componentReadMeasure_le_modulus Λ (-φ) (neg_componentReadBound Λ φ hφ))
  have ha : Integrable (fun x=>(p.rnDeriv μ x).toReal * f x) μ :=
    (integrable_toReal_rnDeriv_mul_iff hP).2 g.integrable
  have hb : Integrable (fun x=>(q.rnDeriv μ x).toReal * f x) μ :=
    (integrable_toReal_rnDeriv_mul_iff hQ).2 g.integrable
  change ∫ x, ((p.rnDeriv μ x).toReal - (q.rnDeriv μ x).toReal) * f x ∂μ = _
  simp_rw [sub_mul]
  rw [integral_sub ha hb,integral_toReal_rnDeriv_mul hP,
    integral_toReal_rnDeriv_mul hQ]
  exact componentReadMeasure_difference Λ φ hφ g

#print axioms componentReadMeasure_add_neg
#print axioms compactDualComponentDensity_eval
/-- Interpret a real continuous test as a test for the original scalar field. -/
def compactRealTests : C(X,ℝ) →ₗ[ℝ] C(X,K) where
  toFun f := ⟨fun x=>(f x : K),RCLike.continuous_ofReal.comp f.continuous⟩
  map_add' f g := ContinuousMap.ext (fun x=>RCLike.ofReal_add (f x) (g x))
  map_smul' r f := ContinuousMap.ext (fun x=>by
    change ((r * f x : ℝ) : K) = r • ((f x : ℝ) : K)
    rw [RCLike.ofReal_mul,RCLike.real_smul_eq_coe_mul])

def compactDualComponent (Λ : C(X,K)→L[K] K) (c : K→ₗ[ℝ]ℝ) : C(X,ℝ)→ₗ[ℝ]ℝ :=
  c.comp ((Λ.restrictScalars ℝ).toLinearMap.comp compactRealTests)

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem compactDualComponent_bound (Λ : C(X,K)→L[K] K) (c : K→ₗ[ℝ]ℝ)
    (hc : ∀ z, |c z|≤‖z‖) :
    ∀ f, 0≤f → |compactDualComponent Λ c f|≤realDualModulus Λ f := by
  intro f hf
  exact (hc (Λ (compactRealTests f))).trans (realDualModulus_ge_norm Λ
    (show 0≤f from hf) (g:=compactRealTests f) (fun x=>by
      change ‖((f x : ℝ) : K)‖≤f x
      have h0 : 0≤f x := hf x
      rw [RCLike.norm_ofReal,abs_of_nonneg h0]))

def compactDualReDensity (Λ : C(X,K)→L[K] K) : X→ℝ :=
  compactDualComponentDensity Λ (compactDualComponent Λ RCLike.reCLM.toLinearMap)
    (compactDualComponent_bound _ _ RCLike.abs_re_le_norm)

def compactDualImDensity (Λ : C(X,K)→L[K] K) : X→ℝ :=
  compactDualComponentDensity Λ (compactDualComponent Λ RCLike.imCLM.toLinearMap)
    (compactDualComponent_bound _ _ RCLike.abs_im_le_norm)

def compactDualScalarDensity (Λ : C(X,K)→L[K] K) (x : X) : K :=
  (compactDualReDensity Λ x : K) + (compactDualImDensity Λ x : K) * RCLike.I

theorem compactDualScalarDensity_integrable (Λ : C(X,K)→L[K] K) :
    Integrable (compactDualScalarDensity Λ) (realOrComplexDualModulusMeasure Λ) := by
  exact (compactDualComponentDensity_integrable Λ _ _).ofReal.add
    ((compactDualComponentDensity_integrable Λ _ _).ofReal.mul_const RCLike.I)

theorem compactDualScalarDensity_eval_real_test (Λ : C(X,K)→L[K] K) (f : C(X,ℝ)) :
    ∫ x, compactDualScalarDensity Λ x * ((f x : ℝ) : K) ∂(realOrComplexDualModulusMeasure Λ) =
      Λ (compactRealTests f) := by
  let μ := realOrComplexDualModulusMeasure Λ
  have evalRe :
      ∫ x, compactDualReDensity Λ x * f x ∂μ=RCLike.re (Λ (compactRealTests f)) :=
    compactDualComponentDensity_eval Λ _ _ f
  have evalIm :
      ∫ x, compactDualImDensity Λ x * f x ∂μ=RCLike.im (Λ (compactRealTests f)) :=
    compactDualComponentDensity_eval Λ _ _ f
  have hreal : Integrable (fun x=>compactDualReDensity Λ x * f x) μ :=
    (compactDualComponentDensity_integrable Λ _ _).mul_bdd
      f.continuous.aestronglyMeasurable (.of_forall (ContinuousMap.norm_coe_le_norm f))
  have himag : Integrable (fun x=>compactDualImDensity Λ x * f x) μ :=
    (compactDualComponentDensity_integrable Λ _ _).mul_bdd
      f.continuous.aestronglyMeasurable (.of_forall (ContinuousMap.norm_coe_le_norm f))
  have e : (fun x=>compactDualScalarDensity Λ x * ((f x : ℝ) : K)) =
      fun x=>((compactDualReDensity Λ x * f x : ℝ) : K) +
        ((compactDualImDensity Λ x * f x : ℝ) : K) * RCLike.I := by
    ext x
    simp only [compactDualScalarDensity,RCLike.ofReal_mul]
    ring
  rw [e,integral_add hreal.ofReal (himag.ofReal.mul_const RCLike.I),
    integral_mul_const,integral_ofReal,integral_ofReal,evalRe,evalIm,RCLike.re_add_im]

/-- Every actual real or complex compact dual functional is integration
against an actual L¹ scalar density relative to its own positive finite
Radon modulus. Compactness need not be metrizable. -/
theorem compactDualScalarDensity_eval [SecondCountableTopology K] (Λ : C(X,K)→L[K] K) (g : C(X,K)) :
    ∫ x, compactDualScalarDensity Λ x * g x ∂(realOrComplexDualModulusMeasure Λ)=Λ g := by
  let fr : C(X,ℝ) := ⟨fun x=>RCLike.re (g x),RCLike.continuous_re.comp g.continuous⟩
  let fi : C(X,ℝ) := ⟨fun x=>RCLike.im (g x),RCLike.continuous_im.comp g.continuous⟩
  have hg : g = compactRealTests fr + (RCLike.I : K) • compactRealTests fi := by
    ext x
    change g x = (RCLike.re (g x) : K) + RCLike.I * (RCLike.im (g x) : K)
    rw [mul_comm RCLike.I]
    exact (RCLike.re_add_im _).symm
  have e : (fun x=>compactDualScalarDensity Λ x * g x) =
      fun x=>compactDualScalarDensity Λ x * ((fr x : ℝ) : K) +
        RCLike.I * (compactDualScalarDensity Λ x * ((fi x : ℝ) : K)) := by
    ext x
    conv_lhs => rw [hg]
    change compactDualScalarDensity Λ x * ((fr x : K) + RCLike.I * (fi x : K))=_
    ring
  have int (f : C(X,ℝ)) :
      Integrable (fun x=>compactDualScalarDensity Λ x * ((f x : ℝ) : K)) (realOrComplexDualModulusMeasure Λ) :=
    (compactDualScalarDensity_integrable Λ).mul_bdd
      (RCLike.continuous_ofReal.comp f.continuous).aestronglyMeasurable
      (.of_forall (fun x=>by rw [RCLike.norm_ofReal];exact ContinuousMap.norm_coe_le_norm f x))
  rw [e,integral_add (int fr) ((int fi).const_mul RCLike.I),integral_const_mul,
    compactDualScalarDensity_eval_real_test,compactDualScalarDensity_eval_real_test]
  conv_rhs => rw [hg,map_add,map_smul]
  rfl

#print axioms compactDualScalarDensity_integrable
#print axioms compactDualScalarDensity_eval
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology
noncomputable section
variable {X K : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [MeasurableSpace X] [BorelSpace X] [RCLike K]
theorem compactRadonDensityIsometry_modulus_surjects
    [SecondCountableTopology K] (Λ : C(X,K)→L[K] K) :
    ∃ d : Lp K 1 (realOrComplexDualModulusMeasure Λ),
      compactRadonDensityIsometry (realOrComplexDualModulusMeasure Λ) d=Λ := by
  let μ := realOrComplexDualModulusMeasure Λ
  let hd := compactDualScalarDensity_integrable Λ
  let m := (memLp_one_iff_integrable).2 hd
  refine ⟨m.toLp _,?_⟩
  ext g
  change compactRadonDensityCLM μ (m.toLp _) g=Λ g
  rw [compactRadonDensityCLM_apply,←compactDualScalarDensity_eval Λ g]
  exact integral_congr_ae (m.coeFn_toLp.mono fun x hx=>congrArg (fun y=>y*g x) hx)

#print axioms compactRadonDensityIsometry_modulus_surjects
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1400000

section DisjointCarriers
variable {X I : Type*} [MeasurableSpace X] [Countable I]

/-- For a countable bank of pairwise singular measures, entire
simultaneous disjoint measurable carriers exist. This deliberately
does not assert a global simultaneous carrier for an arbitrary bank. -/
theorem compactDual_countable_disjoint_full_carriers (ν : I→Measure X)
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) :
    ∃ s : I→Set X, (∀ i,MeasurableSet (s i)) ∧
      Pairwise (fun i j=>Disjoint (s i) (s j)) ∧
      ∀ i, ∀ᵐ x∂ν i, x∈s i := by
  classical
  let C (i j : I) : Set X := if h : j=i then univ else (H h).nullSet
  have hCm (i j : I) : MeasurableSet (C i j) := by
    by_cases h : j=i
    · simp [C,h]
    · simpa only [C,dite_eq_right h] using (H h).measurableSet_nullSet
  have hC (i j : I) : ∀ᵐ x∂ν i, x∈C i j := by
    by_cases h : j=i
    · simp [C,h]
    · simp only [C,dite_eq_right h]
      exact ae_iff.mpr (H h).measure_compl_nullSet
  have hCcross {i j : I} (h : j≠i) : ν j (C i j)=0 := by
    simpa only [C,dite_eq_right h] using (H h).measure_nullSet
  let B (i : I) := ⋂ j, C i j
  have hBm (i : I) : MeasurableSet (B i) := MeasurableSet.iInter (hCm i)
  have hB (i : I) : ∀ᵐ x∂ν i, x∈B i := by
    simpa only [B,mem_iInter] using eventually_countable_forall.mpr (hC i)
  have hBcross {i j : I} (h : j≠i) : ν j (B i)=0 :=
    measure_mono_null (iInter_subset _ j) (hCcross h)
  let Z (i : I) : Set X := ⋃ j : {j : I // j≠i}, B j.1
  let D (i : I) := B i \ Z i
  refine ⟨D,fun i=>(hBm i).diff (MeasurableSet.iUnion fun j=>hBm j.val),?_,?_⟩
  · intro i j he
    exact Set.disjoint_left.mpr fun x hx hy=>hx.2 (mem_iUnion.mpr ⟨⟨j,he.symm⟩,hy.1⟩)
  · intro i
    have hz : ν i (Z i)=0 := measure_iUnion_null fun j=>hBcross j.2.symm
    have hZ : ∀ᵐ x∂ν i,x∉Z i := by
      rw [ae_iff]
      simp only [not_not]
      change ν i (Z i)=0
      exact hz
    filter_upwards [hB i,hZ] with x hx hy
    exact ⟨hx,hy⟩
end DisjointCarriers

section FiniteBands
variable {I X K : Type*} [Fintype I] [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [MeasurableSpace X] [BorelSpace X] [RCLike K] [SecondCountableTopology K]
variable (ν : I→Measure X) [∀ i, (ν i).Regular] [∀ i, IsFiniteMeasure (ν i)]

omit [Fintype I] in
theorem compactDual_finset_reference_regular (s : Finset I) : (∑ i∈s,ν i).Regular := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    infer_instance
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact inferInstance

omit [Fintype I] [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] [∀ (i : I), (ν i).Regular] in
theorem compactDual_finset_reference_finite (s : Finset I) : IsFiniteMeasure (∑ i∈s,ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    infer_instance
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact inferInstance

/-- Finite singular bands have exact additive norms in the physical
dual, proved by one measurable phase on disjoint full carriers and
one sequence of actual continuous tests. -/
theorem compactDual_finite_singular_band_norm
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (d : ∀ i,Lp K 1 (ν i)) :
    ‖∑ i,compactRadonDensityIsometry (ν i) (d i)‖=∑ i,‖d i‖ := by
  classical
  let Λ : C(X,K)→L[K] K := ∑ i,compactRadonDensityIsometry (ν i) (d i)
  change ‖Λ‖=_
  apply le_antisymm
  · exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _=> (compactRadonDensityIsometry (ν i)).norm_map (d i))
  · obtain ⟨s,hs,hD,hfull⟩ := compactDual_countable_disjoint_full_carriers ν H
    let μ : Measure X := ∑ i,ν i
    let _ : μ.Regular := compactDual_finset_reference_regular ν Finset.univ
    let _ : IsFiniteMeasure μ := compactDual_finset_reference_finite ν Finset.univ
    have hν (i : I) : ν i≤μ := by
      have he : ν i + ∑ j ∈ Finset.univ.erase i,ν j=μ := Finset.add_sum_erase _ _ (Finset.mem_univ i)
      rw [←he]
      exact Measure.le_add_right le_rfl
    let p (x : X) : K := ∑ i,(s i).indicator (fun y=>compactDualPhase ((d i) y)) x
    have hpAt (i : I) (x : X) (hx : x∈s i) : p x=compactDualPhase ((d i) x) := by
      dsimp only [p]
      rw [Finset.sum_eq_single i,indicator_of_mem hx]
      · intro j _ hj
        exact indicator_of_notMem (fun hy => Set.disjoint_left.mp (hD hj) hy hx) _
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hp : AEStronglyMeasurable p μ := by
      apply Measurable.aestronglyMeasurable
      apply Finset.measurable_sum
      intro i _
      exact (compactDualPhase_measurable.comp (Lp.stronglyMeasurable (d i)).measurable).indicator (hs i)
    have hpB (x : X) : ‖p x‖≤1 := by
      by_cases h : ∃ i,x∈s i
      · obtain ⟨i,hi⟩ := h
        rw [hpAt i x hi]
        exact compactDualPhase_norm_le _
      · have hz (i : I) : x∉s i := fun hj=>h ⟨i,hj⟩
        simp [p,hz]
    obtain ⟨G,hG,hLim⟩ := compactDual_unit_test_approximation μ p hp (.of_forall hpB)
    have hEval (i : I) :
        Tendsto (fun n=>compactRadonDensityIsometry (ν i) (d i) (G n)) atTop
          (𝓝 (((‖d i‖ : ℝ) : K))) := by
      have hObs (n : ℕ) : compactRadonDensityIsometry (ν i) (d i) (G n)=
          ∫ x,(d i) x * G n x ∂(ν i) := rfl
      simp_rw [hObs]
      have hq : Tendsto (fun n=>∫ x,(d i) x * G n x ∂(ν i)) atTop
          (𝓝 (∫ x,(d i) x * p x ∂(ν i))) := by
        apply tendsto_integral_of_dominated_convergence (fun x=>‖(d i) x‖)
        · exact fun n=>(L1.integrable_coeFn (d i)).aestronglyMeasurable.mul
            (G n).continuous.aestronglyMeasurable
        · exact (L1.integrable_coeFn (d i)).norm
        · exact fun n=>.of_forall fun x=>by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm _ _).trans (hG n))
        · filter_upwards [(ae_mono (hν i)) hLim] with x hx
          exact tendsto_const_nhds.mul hx
      have hEnd : (∫ x,(d i) x * p x ∂(ν i)) = (((‖d i‖ : ℝ)) : K) := by
        rw [L1.norm_eq_integral_norm,←integral_ofReal]
        apply integral_congr_ae
        filter_upwards [hfull i] with x hx
        rw [hpAt i x hx,compactDualPhase_mul]
      rwa [hEnd] at hq
    have hEvalSum : Tendsto (fun n=>Λ (G n)) atTop (𝓝 ((↑(∑ i,‖d i‖) : K))) := by
      have hsum := tendsto_finsetSum Finset.univ fun i (_ : i∈Finset.univ)=>hEval i
      have he (n : ℕ) : Λ (G n)=∑ i,compactRadonDensityIsometry (ν i) (d i) (G n) := by simp [Λ]
      simpa only [he,RCLike.ofReal_sum] using hsum
    have ha : ‖(↑(∑ i,‖d i‖) : K)‖≤‖Λ‖ :=
      le_of_tendsto' (continuous_norm.tendsto _ |>.comp hEvalSum) fun n=>
        (Λ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (hG n))
    rwa [RCLike.norm_ofReal,abs_of_nonneg (Finset.sum_nonneg fun _ _=>norm_nonneg _)] at ha
end FiniteBands

#print axioms compactDual_countable_disjoint_full_carriers
#print axioms compactDual_finite_singular_band_norm
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 950000

variable {X I K : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [MeasurableSpace X] [BorelSpace X] [RCLike K] [SecondCountableTopology K]
variable (ν : I→Measure X) [∀ i, (ν i).Regular] [∀ i, IsFiniteMeasure (ν i)]

/-- The physical sum on the actual dependent ℓ¹ family. Its linear
operations here retain their explicit norm-summability condition. -/
def compactDualBandAssembly (d : ∀ i,Lp K 1 (ν i)) : C(X,K)→L[K] K :=
  ∑' i, compactRadonDensityIsometry (ν i) (d i)

theorem compactDualBandAssembly_summable (d : ∀ i,Lp K 1 (ν i))
    (hd : Summable (fun i=>‖d i‖)) :
    Summable (fun i=>compactRadonDensityIsometry (ν i) (d i)) := by
  apply Summable.of_norm
  exact hd.congr fun i=>(compactRadonDensityIsometry (ν i)).norm_map (d i) |>.symm

theorem compactDualBandAssembly_add (d e : ∀ i,Lp K 1 (ν i))
    (hd : Summable (fun i=>‖d i‖)) (he : Summable (fun i=>‖e i‖)) :
    compactDualBandAssembly ν (d+e)=compactDualBandAssembly ν d+compactDualBandAssembly ν e := by
  unfold compactDualBandAssembly
  simp only [Pi.add_apply,map_add]
  exact (compactDualBandAssembly_summable ν d hd).tsum_add (compactDualBandAssembly_summable ν e he)

theorem compactDualBandAssembly_sub (d e : ∀ i,Lp K 1 (ν i))
    (hd : Summable (fun i=>‖d i‖)) (he : Summable (fun i=>‖e i‖)) :
    compactDualBandAssembly ν (d-e)=compactDualBandAssembly ν d-compactDualBandAssembly ν e := by
  unfold compactDualBandAssembly
  simp only [Pi.sub_apply,map_sub]
  exact (compactDualBandAssembly_summable ν d hd).tsum_sub (compactDualBandAssembly_summable ν e he)

theorem compactDualBandAssembly_smul (d : ∀ i,Lp K 1 (ν i)) (c : K) :
    compactDualBandAssembly ν (c • d)=c • compactDualBandAssembly ν d := by
  unfold compactDualBandAssembly
  simp only [Pi.smul_apply,map_smul]
  exact tsum_const_smul'' c

theorem compactDual_norm_on_finite_piece (H : Pairwise (fun i j=>ν i ⟂ₘ ν j))
    (d : ∀ i,Lp K 1 (ν i)) (s : Finset I) :
    ‖∑ i∈s,compactRadonDensityIsometry (ν i) (d i)‖=∑ i∈s,‖d i‖ := by
  classical
  rw [Finset.sum_subtype s (fun _=>Iff.rfl),Finset.sum_subtype s (fun _=>Iff.rfl)]
  exact compactDual_finite_singular_band_norm (fun i : s=>ν i)
    (fun i j h=>H (fun e=>h (Subtype.ext e))) (fun i=>d i)

theorem compactDualBandAssembly_norm (H : Pairwise (fun i j=>ν i ⟂ₘ ν j))
    (d : ∀ i,Lp K 1 (ν i)) (hd : Summable (fun i=>‖d i‖)) :
    ‖compactDualBandAssembly ν d‖=∑' i,‖d i‖ := by
  have hs := (compactDualBandAssembly_summable ν d hd).hasSum
  have ha : Tendsto (fun s : Finset I=>‖∑ i∈s,compactRadonDensityIsometry (ν i) (d i)‖)
      atTop (𝓝 ‖compactDualBandAssembly ν d‖) :=
    (continuous_norm.tendsto _).comp hs
  have hb : Tendsto (fun s : Finset I=>∑ i∈s,‖d i‖) atTop (𝓝 (∑' i,‖d i‖)) := hd.hasSum
  simp_rw [compactDual_norm_on_finite_piece ν H d] at ha
  exact tendsto_nhds_unique ha hb

theorem compactDualBandAssembly_injective (H : Pairwise (fun i j=>ν i ⟂ₘ ν j))
    (d e : ∀ i,Lp K 1 (ν i)) (hd : Summable (fun i=>‖d i‖)) (he : Summable (fun i=>‖e i‖))
    (h : compactDualBandAssembly ν d=compactDualBandAssembly ν e) : d=e := by
  have hs : Summable (fun i=>‖(d-e) i‖) :=
    (hd.add he).of_nonneg_of_le (fun _=>norm_nonneg _) (fun i=>norm_sub_le (d i) (e i))
  have h0 : ∑' i,‖(d-e) i‖=0 := by
    rw [←compactDualBandAssembly_norm ν H _ hs,compactDualBandAssembly_sub ν d e hd he,h,sub_self,norm_zero]
  funext i
  have hi : ‖(d-e) i‖ ≤∑' j,‖(d-e) j‖ := hs.le_tsum i (fun _ _=>norm_nonneg _)
  rw [h0] at hi
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hi (norm_nonneg _)))

#print axioms compactDualBandAssembly_norm
#print axioms compactDualBandAssembly_injective
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1150000
variable {X I : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [MeasurableSpace X] [BorelSpace X]

def compactDualBandPart (μ ν : Measure X) : Measure X :=
  ν.withDensity (μ.rnDeriv ν)

def CompactDualSaturatedBank (ν : I→Measure X) : Prop :=
  ∀ (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular], μ≠0 → ∃ i, ¬ μ ⟂ₘ ν i

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem compactDualBandPart_le (μ ν : Measure X) :
    compactDualBandPart μ ν ≤ μ := Measure.withDensity_rnDeriv_le μ ν

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem compactDualBandPart_ac (μ ν : Measure X) :
    compactDualBandPart μ ν ≪ ν := withDensity_absolutelyContinuous _ _

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem compactDual_activeBands_countable (μ : Measure X) [IsFiniteMeasure μ]
    (ν : I→Measure X) (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) :
    {i | compactDualBandPart μ (ν i)≠0}.Countable := by
  exact LocalMultiplicity.countable_nonzero_singular_finite_bank μ
    (fun i=>compactDualBandPart μ (ν i))
    (fun i=>isFiniteMeasure_of_le μ (compactDualBandPart_le μ (ν i)))
    (fun i=>Measure.absolutelyContinuous_of_le (compactDualBandPart_le μ (ν i)))
    (fun i j h=>(H h).mono_ac (compactDualBandPart_ac μ (ν i)) (compactDualBandPart_ac μ (ν j)))

/-- The full modulus test lives in the countably many actually active
bands. The physical carriers are constructed only relative to this
test. No single chosen spatial carrier for an arbitrary bank is used. -/
theorem compactDual_saturatedBank_decompose (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (ν : I→Measure X) [∀ i,IsFiniteMeasure (ν i)]
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hS : CompactDualSaturatedBank ν) :
    μ=Measure.sum (fun i : {i // compactDualBandPart μ (ν i)≠0}=>compactDualBandPart μ (ν i)) := by
  classical
  let R (i : I) := compactDualBandPart μ (ν i)
  let J := {i : I // R i≠0}
  let _ : Countable J := (compactDual_activeBands_countable μ ν H).to_subtype
  let _ (j : J) : IsFiniteMeasure (R j.1) := isFiniteMeasure_of_le μ (compactDualBandPart_le μ (ν j.1))
  have hPair : Pairwise (fun i j : J=>R i.1 ⟂ₘ R j.1) := by
    intro i j h
    exact (H (fun e=>h (Subtype.ext e))).mono_ac
      (compactDualBandPart_ac μ (ν i.1)) (compactDualBandPart_ac μ (ν j.1))
  obtain ⟨A,mA,hA,hAfull⟩ := compactDual_countable_disjoint_full_carriers (fun i : J=>R i.1) hPair
  choose D mD hD hDfull using fun i : J=>
    InvariantsUniversality.Transport.JointOptimalLaws.positive_density_carrier_controls_both μ (R i.1)
      (Measure.absolutelyContinuous_of_le (compactDualBandPart_le μ (ν i.1)))
  let W (i : J) := A i ∩ D i
  have mW (i : J) : MeasurableSet (W i) := (mA i).inter (mD i)
  have wSep : Pairwise (Disjoint on W) := fun i j h=>
    (hA h).mono inter_subset_left inter_subset_left
  have wFull (i : J) : (R i.1).restrict (W i)=R i.1 := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [hAfull i, (ae_iff.mpr (hDfull i) : ∀ᵐ x ∂(R i.1),x∈D i)] with x hx hy
    exact ⟨hx,hy⟩
  have wAC (i : J) : μ.restrict (W i) ≪ ν i.1 :=
    ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_right le_rfl)).trans
      (hD i)).trans (compactDualBandPart_ac μ (ν i.1))
  have split (i : I) : μ=μ.singularPart (ν i)+R i :=
    Measure.haveLebesgueDecomposition_add μ (ν i)
  have wEq (i : J) : μ.restrict (W i)=R i.1 := by
    have zs : (μ.singularPart (ν i.1)).restrict (W i)=0 := by
      apply Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
      · exact (Measure.absolutelyContinuous_of_le
          (Measure.restrict_mono le_rfl (Measure.singularPart_le μ (ν i.1)))).trans (wAC i)
      · exact (Measure.mutuallySingular_singularPart μ (ν i.1)).restrict _
    rw [split i.1,Measure.restrict_add,zs,wFull,zero_add]
  let U := ⋃ i, W i
  have mU : MeasurableSet U := MeasurableSet.iUnion mW
  let σ := μ.restrict Uᶜ
  let _ : IsFiniteMeasure σ := isFiniteMeasure_of_le μ Measure.restrict_le_self
  let _ : σ.Regular := regular_of_le_finite_regular (σ:=σ) Measure.restrict_le_self
  have hσ (i : I) : σ ⟂ₘ ν i := by
    have hz : (R i).restrict Uᶜ=0 := by
      by_cases h : R i=0
      · simp [h]
      · let j : J := ⟨i,h⟩
        have hU : Uᶜ ⊆ (W j)ᶜ := compl_subset_compl.mpr (subset_iUnion W j)
        have hn : R i (W j)ᶜ=0 := by
          have he := congrArg (fun t : Measure X=>t (W j)ᶜ) (wFull j)
          rwa [Measure.restrict_apply (mW j).compl,compl_inter_self,measure_empty,eq_comm] at he
        exact Measure.restrict_eq_zero.mpr (measure_mono_null hU hn)
    change μ.restrict Uᶜ ⟂ₘ ν i
    rw [split i,Measure.restrict_add,hz,add_zero]
    exact (Measure.mutuallySingular_singularPart μ (ν i)).restrict _
  have hz : σ=0 := by
    by_contra hh
    obtain ⟨i,iH⟩ := hS σ hh
    exact iH (hσ i)
  calc μ = μ.restrict U + σ := (Measure.restrict_add_restrict_compl mU).symm
    _ = μ.restrict U := by rw [hz,add_zero]
    _ = Measure.sum (fun i : J=> μ.restrict (W i)) := Measure.restrict_iUnion wSep mW
    _ = Measure.sum (fun i : J=>R i.1) := congrArg Measure.sum (funext wEq)

#print axioms compactDual_activeBands_countable
#print axioms compactDual_saturatedBank_decompose
end
end InvariantsAndUniversality.MeasureGeometry


open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1000000
variable {X I K : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [MeasurableSpace X] [BorelSpace X] [RCLike K] [SecondCountableTopology K]

theorem compactDual_saturatedBank_decompose_all (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (ν : I→Measure X) [∀ i,IsFiniteMeasure (ν i)]
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hS : CompactDualSaturatedBank ν) :
    μ=Measure.sum (fun i=>compactDualBandPart μ (ν i)) := by
  classical
  let R (i : I) := compactDualBandPart μ (ν i)
  let A : Set I := {i | R i≠0}
  have ha : μ=Measure.sum (fun i : A=>R i.1) := compactDual_saturatedBank_decompose μ ν H hS
  have he : Measure.sum (fun i : ↥(Aᶜ : Set I)=>R i.1)=0 := by
    have hz (i : ↥(Aᶜ : Set I)) : R i.1=0 := not_ne_iff.mp i.2
    change Measure.sum _=0
    simp_rw [hz,Measure.sum_zero]
  have hdecomp := Measure.sum_add_sum_compl A R
  rw [he,add_zero] at hdecomp
  exact ha.trans hdecomp

variable (ν : I→Measure X) [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)]

/-- Every actual real or complex dual functional is the summable
physical sum of its densities along a saturated bank of pairwise
singular finite Radon laws. The same norm-preserving assembly works
even for an uncountable bank, using countably many active rows of
this particular modulus. -/
theorem compactDualBandAssembly_surjective_of_density
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hS : CompactDualSaturatedBank ν)
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (Λ : C(X,K)→L[K] K) (z : X→K) (hz : Integrable z μ)
    (hDensity : ∀ g : C(X,K),∫ x,z x*g x∂μ=Λ g) :
    ∃ d : ∀ i,Lp K 1 (ν i), Summable (fun i=>‖d i‖) ∧ compactDualBandAssembly ν d=Λ ∧
      ∀ i, (d i : X→K) =ᵐ[ν i] (fun x=>(μ.rnDeriv (ν i) x).toReal • z x) := by
  let R (i : I) := compactDualBandPart μ (ν i)
  let w (i : I) (x : X) := ((μ.rnDeriv (ν i) x).toReal : ℝ) • z x
  have hR : μ=Measure.sum R := compactDual_saturatedBank_decompose_all μ ν H hS
  have hw (i : I) : Integrable (w i) (ν i) :=
    (integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _)).mp
      (hz.mono_measure (compactDualBandPart_le μ (ν i)))
  let hL (i : I) := memLp_one_iff_integrable.mpr (hw i)
  let d : ∀ i,Lp K 1 (ν i) := fun i=>(hL i).toLp (w i)
  have hn (i : I) : ‖d i‖=∫ x,‖z x‖∂(R i) := by
    rw [L1.norm_eq_integral_norm]
    have he : ∫ x,‖d i x‖∂(ν i)=∫ x,‖w i x‖∂(ν i) :=
      integral_congr_ae ((hL i).coeFn_toLp.mono fun x e=>congrArg norm e)
    rw [he]
    change (∫ x,‖((μ.rnDeriv (ν i) x).toReal : ℝ) • z x‖∂(ν i)) =
      ∫ x,‖z x‖ ∂(ν i).withDensity (μ.rnDeriv (ν i))
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _) (fun x=>‖z x‖)]
    exact integral_congr_ae (.of_forall (fun x=>by
      change ‖(μ.rnDeriv (ν i) x).toReal • z x‖=(μ.rnDeriv (ν i) x).toReal • ‖z x‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,smul_eq_mul]))
  have hnSum : Summable (fun i=>‖d i‖) := by
    have he : Integrable (fun x=>‖z x‖) (Measure.sum R) := hR ▸ hz.norm
    exact (hasSum_integral_measure he).summable.congr (fun i=>(hn i).symm)
  have hEval (i : I) (g : C(X,K)) :
      compactRadonDensityIsometry (ν i) (d i) g=∫ x,z x*g x∂(R i) := by
    change (∫ x,d i x*g x∂(ν i)) = _
    have he : ∫ x,d i x*g x∂(ν i)=∫ x,w i x*g x∂(ν i) :=
      integral_congr_ae ((hL i).coeFn_toLp.mono fun x e=>congrArg (fun y=>y*g x) e)
    rw [he]
    change (∫ x,((μ.rnDeriv (ν i) x).toReal • z x)*g x∂(ν i)) =
      ∫ x,z x*g x ∂(ν i).withDensity (μ.rnDeriv (ν i))
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _) (fun x=>z x*g x)]
    exact integral_congr_ae (.of_forall (fun x=>by simp only [RCLike.real_smul_eq_coe_mul,mul_assoc]))
  refine ⟨d,hnSum,?_,fun i=>(hL i).coeFn_toLp⟩
  ext g
  have hs := (compactDualBandAssembly_summable ν d hnSum).hasSum
  have hy := (ContinuousLinearMap.apply K K g).hasSum hs
  have iG : Integrable (fun x=>z x*g x) (Measure.sum R) :=
    hR ▸ hz.mul_bdd g.continuous.aestronglyMeasurable (.of_forall (ContinuousMap.norm_coe_le_norm g))
  have hg := hasSum_integral_measure iG
  have he (i : I) : (ContinuousLinearMap.apply K K g)
      (compactRadonDensityIsometry (ν i) (d i))=∫ x,z x*g x∂(R i) := hEval i g
  simp_rw [he] at hy
  have H := hy.unique hg
  change (compactDualBandAssembly ν d) g = _ at H
  rw [←hR] at H
  exact H.trans (hDensity g)

theorem compactDualBandAssembly_surjective
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hS : CompactDualSaturatedBank ν)
    (Λ : C(X,K)→L[K] K) :
    ∃ d : ∀ i,Lp K 1 (ν i), Summable (fun i=>‖d i‖) ∧ compactDualBandAssembly ν d=Λ := by
  obtain ⟨d,hs,he,_⟩ := compactDualBandAssembly_surjective_of_density ν H hS
    (realOrComplexDualModulusMeasure Λ) Λ (compactDualScalarDensity Λ)
    (compactDualScalarDensity_integrable Λ) (compactDualScalarDensity_eval Λ)
  exact ⟨d,hs,he⟩

#print axioms compactDual_saturatedBank_decompose_all
#print axioms compactDualBandAssembly_surjective
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 950000
variable {X I : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [MeasurableSpace X] [BorelSpace X]

def CompactDualPositive (Λ : C(X,ℝ)→L[ℝ]ℝ) : Prop :=
  ∀ g : C(X,ℝ),0≤g → 0≤Λ g

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem compactDual_positive_modulus_eq (Λ : C(X,ℝ)→L[ℝ]ℝ)
    (hΛ : CompactDualPositive Λ) (f : C(X,ℝ)) (hf : 0≤f) :
    realDualModulus Λ f=Λ f := by
  apply le_antisymm
  · refine csSup_le (realDualTestValues_nonempty Λ hf) ?_
    rintro _ ⟨g,hg,rfl⟩
    have H : 0≤f-g := sub_nonneg.mpr (fun x=> (le_abs_self _).trans (hg x))
    have h := hΛ _ H
    change Λ g≤Λ f
    rwa [map_sub,sub_nonneg] at h
  · change RCLike.re (Λ f) ≤ realDualModulus Λ f
    exact realDualModulus_ge Λ (g:=f) (fun x=>by
      have hx : 0≤f x := hf x
      exact (Real.norm_of_nonneg hx).le)

theorem compactDual_positive_integral_eq (Λ : C(X,ℝ)→L[ℝ]ℝ)
    (hΛ : CompactDualPositive Λ) (f : C(X,ℝ)) :
    ∫ x,f x∂realOrComplexDualModulusMeasure Λ=Λ f := by
  let a := realContinuousPosPart f
  let b := realContinuousPosPart (-f)
  have he : a-b=f := realContinuousPosPart_sub_neg f
  have ha : 0≤a := realContinuousPosPart_nonneg _
  have hb : 0≤b := realContinuousPosPart_nonneg _
  have d (g : C(X,ℝ)) (hg : 0≤g) :
      ∫ x,g x∂realOrComplexDualModulusMeasure Λ=Λ g := by
    rw [realOrComplexDualModulusMeasure_integral Λ hg,compactDual_positive_modulus_eq Λ hΛ g hg]
  have ia : Integrable a (realOrComplexDualModulusMeasure Λ) :=
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ib : Integrable b (realOrComplexDualModulusMeasure Λ) :=
    b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←he,show ⇑(a-b)=(fun x=>a x-b x) from rfl,integral_sub ia ib,d a ha,d b hb,map_sub]

variable (ν : I→Measure X) [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)]

/-- The real physical assembly preserves and reflects the whole
positive cone. Hence the isometric comparison of such banks is a
Banach-lattice isometry, not only a distance statement. -/
theorem compactDualBandAssembly_positive_iff
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hS : CompactDualSaturatedBank ν)
    (d : ∀ i,Lp ℝ 1 (ν i)) (hd : Summable (fun i=>‖d i‖)) :
    CompactDualPositive (compactDualBandAssembly ν d) ↔ ∀ i,0≤d i := by
  constructor
  · intro hp
    let Λ : C(X,ℝ)→L[ℝ]ℝ := compactDualBandAssembly ν d
    let μ := realOrComplexDualModulusMeasure Λ
    let z : X→ℝ := fun _=>1
    have e (g : C(X,ℝ)) : ∫ x,z x*g x∂μ=Λ g := by
      simp only [z,one_mul]
      exact compactDual_positive_integral_eq Λ hp g
    obtain ⟨a,ha,he,hdens⟩ := compactDualBandAssembly_surjective_of_density ν H hS μ Λ z
      (integrable_const 1) e
    have hda : d=a := compactDualBandAssembly_injective ν H d a hd ha he.symm
    intro i
    rw [hda]
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [hdens i] with x hx
    change 0≤(a i) x
    rw [hx]
    exact mul_nonneg ENNReal.toReal_nonneg zero_le_one
  · intro hp g hg
    have hs := (ContinuousLinearMap.apply ℝ ℝ g).hasSum (compactDualBandAssembly_summable ν d hd).hasSum
    have hpos (i : I) : 0≤compactRadonDensityIsometry (ν i) (d i) g := by
      change 0≤∫ x,d i x*g x∂(ν i)
      apply integral_nonneg_of_ae
      filter_upwards [(Lp.coeFn_nonneg _).mpr (hp i)] with x hx
      exact mul_nonneg hx (hg x)
    change 0≤(ContinuousLinearMap.apply ℝ ℝ g) (compactDualBandAssembly ν d)
    unfold compactDualBandAssembly
    rw [←hs.tsum_eq]
    exact tsum_nonneg hpos

#print axioms compactDual_positive_integral_eq
#print axioms compactDualBandAssembly_positive_iff
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function Topology Ordinal
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
open scoped ENNReal NNReal Topology BigOperators Cardinal
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 900000
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [m : MeasurableSpace X] [BorelSpace X]

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem compactDual_bottom_zero_dichotomy (μ : Measure X)
    (H : RelativelyHomogeneous (large:=m) μ ⊥ univ 0) (A : Set X) (hA : MeasurableSet A) :
    μ A=0 ∨ μ Aᶜ=0 := by
  obtain ⟨B,mB,hB⟩ := homogeneous_zero_complete H A hA
  rcases MeasurableSpace.measurableSet_bot_iff.mp mB with h|h
  · subst B
    left
    have hz : ∀ᵐ x∂μ,x∉A := hB.mono fun _ h hx=> (h.mpr hx).elim
    simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hz
  · subst B
    right
    exact ae_iff.mp (hB.mono fun x h=>h.mp (mem_univ x))

/-- A zero-type Radon probability is an actual point mass, without
second countability or a spatial assumption on its measure algebra. -/
theorem compactDual_bottom_zero_dirac (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    (H : RelativelyHomogeneous (large:=m) μ ⊥ univ 0) :
    ∃ x : X, μ=Measure.dirac x := by
  classical
  let B := {U : Set X // IsOpen U ∧ μ U=0}
  have hx : (⋃ U : B,U.val)ᶜ.Nonempty := by
    by_contra h
    have hAll : (univ : Set X)⊆⋃ U : B,U.val := by
      intro y _
      by_contra hy
      exact h ⟨y,hy⟩
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun U : B=>U.val) (fun U=>U.2.1) hAll
    have hZ : μ (⋃ i∈s,i.val)=0 := by
      exact (measure_biUnion_null_iff s.finite_toSet.countable).2 (fun i _=>i.2.2)
    exact (show μ univ≠0 by simp) (measure_mono_null hs hZ)
  obtain ⟨x,hx⟩ := hx
  have hO (U : Set X) (hU : IsOpen U) (hxU : x∈U) : μ U=1 := by
    have hn : μ U≠0 := fun h=>hx (mem_iUnion.mpr ⟨⟨U,hU,h⟩,hxU⟩)
    have hz := (compactDual_bottom_zero_dichotomy μ H U hU.measurableSet).resolve_left hn
    have he : μ U + μ Uᶜ = μ univ := measure_add_measure_compl hU.measurableSet
    rwa [hz,add_zero,measure_univ] at he
  have h1 : μ {x}=1 := by
    apply le_antisymm (by simpa using (measure_mono (μ:=μ) (subset_univ ({x} : Set X)))) ?_
    rw [Set.measure_eq_iInf_isOpen]
    exact le_iInf fun U=>le_iInf fun hxU=>le_iInf fun hU=>(hO U hU (hxU (mem_singleton x))).ge
  have hz := (compactDual_bottom_zero_dichotomy μ H ({x} : Set X) (MeasurableSet.singleton x)).resolve_left
    (by simp [h1])
  refine ⟨x,?_⟩
  have hRestrict : μ.restrict ({x} : Set X)=μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)
  rw [Measure.restrict_singleton,h1,one_smul] at hRestrict
  exact hRestrict.symm

omit [CompactSpace X] in
theorem compactDual_positive_type_replicate (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    (κ : Cardinal.{u}) (hp : 0<κ) (H : RelativelyHomogeneous (large:=m) μ ⊥ univ κ) :
    ∃ R : ℕ→Measure X,
      (∀ n,IsProbabilityMeasure (R n) ∧ (R n).Regular ∧ R n≪μ ∧
        RelativelyHomogeneous (large:=m) (R n) ⊥ univ κ) ∧
      Pairwise (fun i j=>R i ⟂ₘ R j) ∧ μ≪Measure.sum R := by
  obtain ⟨R,hR,hsep,hcov⟩ := physical_replicate_positive_type_recovered (large:=m) μ ⊥ bot_le κ hp H
  refine ⟨R,fun n=>?_,hsep,hcov⟩
  obtain ⟨fin,ac,eq,hType⟩ := hR n
  let _ : IsFiniteMeasure (R n) := fin
  have he := congrArg (fun r : Measure (View X (⊥ : MeasurableSpace X))=>r univ) eq
  rw [observable_total,observable_total] at he
  have hP : (R n) univ=1 := he.trans (measure_univ (μ:=μ))
  exact ⟨⟨hP⟩,ordinary_finite_regular_of_ac ac,ac,hType⟩

#print axioms compactDual_bottom_zero_dirac
#print axioms compactDual_positive_type_replicate
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function Topology
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1300000
variable {X Y I K : Type*}
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
 [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
 [RCLike K] [SecondCountableTopology K]

def compactDualBandCoordinates (ν : I→Measure X) [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)]
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hS : CompactDualSaturatedBank ν)
    (Λ : C(X,K)→L[K] K) : ∀ i,Lp K 1 (ν i) :=
  (compactDualBandAssembly_surjective ν H hS Λ).choose

theorem compactDualBandCoordinates_spec (ν : I→Measure X)
    [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)]
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hS : CompactDualSaturatedBank ν)
    (Λ : C(X,K)→L[K] K) :
    Summable (fun i=>‖compactDualBandCoordinates ν H hS Λ i‖) ∧
      compactDualBandAssembly ν (compactDualBandCoordinates ν H hS Λ)=Λ :=
  (compactDualBandAssembly_surjective ν H hS Λ).choose_spec

theorem compactDualBandCoordinates_add (ν : I→Measure X)
    [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)]
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hS : CompactDualSaturatedBank ν)
    (a b : C(X,K)→L[K] K) :
    compactDualBandCoordinates ν H hS (a+b)=
      compactDualBandCoordinates ν H hS a+compactDualBandCoordinates ν H hS b := by
  let x := compactDualBandCoordinates ν H hS a
  let y := compactDualBandCoordinates ν H hS b
  have hx := (compactDualBandCoordinates_spec ν H hS a).1
  have hy := (compactDualBandCoordinates_spec ν H hS b).1
  have hz : Summable (fun i=>‖(x+y) i‖) :=
    (hx.add hy).of_nonneg_of_le (fun _=>norm_nonneg _) (fun i=>norm_add_le (x i) (y i))
  apply compactDualBandAssembly_injective ν H _ _ (compactDualBandCoordinates_spec ν H hS (a+b)).1 hz
  rw [(compactDualBandCoordinates_spec ν H hS (a+b)).2,compactDualBandAssembly_add ν x y hx hy,
    (compactDualBandCoordinates_spec ν H hS a).2,(compactDualBandCoordinates_spec ν H hS b).2]

theorem compactDualBandCoordinates_smul (ν : I→Measure X)
    [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)]
    (H : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (hS : CompactDualSaturatedBank ν)
    (c : K) (a : C(X,K)→L[K] K) :
    compactDualBandCoordinates ν H hS (c • a)=c • compactDualBandCoordinates ν H hS a := by
  let x := compactDualBandCoordinates ν H hS a
  have hx := (compactDualBandCoordinates_spec ν H hS a).1
  have hz : Summable (fun i=>‖(c • x) i‖) := by
    simpa only [Pi.smul_apply,norm_smul] using hx.mul_left ‖c‖
  apply compactDualBandAssembly_injective ν H _ _ (compactDualBandCoordinates_spec ν H hS (c • a)).1 hz
  rw [(compactDualBandCoordinates_spec ν H hS (c • a)).2,compactDualBandAssembly_smul ν x c,
    (compactDualBandCoordinates_spec ν H hS a).2]

section Cross
variable (ν : I→Measure X) [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)]
 (ρ : I→Measure Y) [∀ i,(ρ i).Regular] [∀ i,IsFiniteMeasure (ρ i)]
 (hν : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (sν : CompactDualSaturatedBank ν)
 (hρ : Pairwise (fun i j=>ρ i ⟂ₘ ρ j)) (sρ : CompactDualSaturatedBank ρ)
 (T : ∀ i,Lp K 1 (ν i) ≃ₗᵢ[K] Lp K 1 (ρ i))

def compactDualMatchedBankIsometry : (C(X,K)→L[K] K) →ₗᵢ[K] (C(Y,K)→L[K] K) where
  toFun a := compactDualBandAssembly ρ (fun i=>T i (compactDualBandCoordinates ν hν sν a i))
  map_add' a b := by
    have h (x : C(X,K)→L[K] K) : Summable (fun i=>‖T i (compactDualBandCoordinates ν hν sν x i)‖) := by
      simpa only [LinearIsometryEquiv.norm_map] using (compactDualBandCoordinates_spec ν hν sν x).1
    rw [compactDualBandCoordinates_add]
    simp only [Pi.add_apply,map_add]
    exact compactDualBandAssembly_add ρ _ _ (h a) (h b)
  map_smul' c a := by
    rw [compactDualBandCoordinates_smul]
    simp only [Pi.smul_apply,map_smul]
    exact compactDualBandAssembly_smul ρ _ _
  norm_map' a := by
    change ‖compactDualBandAssembly ρ (fun i=>T i (compactDualBandCoordinates ν hν sν a i))‖=‖a‖
    have hs := (compactDualBandCoordinates_spec ν hν sν a).1
    have hs' : Summable (fun i=>‖T i (compactDualBandCoordinates ν hν sν a i)‖) := by
      simpa only [LinearIsometryEquiv.norm_map] using hs
    rw [compactDualBandAssembly_norm ρ hρ _ hs']
    simp only [LinearIsometryEquiv.norm_map]
    rw [←compactDualBandAssembly_norm ν hν _ hs,(compactDualBandCoordinates_spec ν hν sν a).2]

include sρ in
theorem compactDualMatchedBankIsometry_surjective :
    Surjective (compactDualMatchedBankIsometry ν ρ hν sν hρ T) := by
  intro b
  let y := compactDualBandCoordinates ρ hρ sρ b
  let x (i : I) := (T i).symm (y i)
  have hx : Summable (fun i=>‖x i‖) := by
    simpa only [x,LinearIsometryEquiv.norm_map] using (compactDualBandCoordinates_spec ρ hρ sρ b).1
  let a := compactDualBandAssembly ν x
  refine ⟨a,?_⟩
  have e : compactDualBandCoordinates ν hν sν a=x :=
    compactDualBandAssembly_injective ν hν _ _ (compactDualBandCoordinates_spec ν hν sν a).1 hx
      (compactDualBandCoordinates_spec ν hν sν a).2
  change compactDualBandAssembly ρ (fun i=>T i (compactDualBandCoordinates ν hν sν a i))=b
  rw [e]
  simpa only [x,LinearIsometryEquiv.apply_symm_apply] using (compactDualBandCoordinates_spec ρ hρ sρ b).2

include sρ in
def compactDualMatchedBankEquiv : (C(X,K)→L[K] K) ≃ₗᵢ[K] (C(Y,K)→L[K] K) := by
  let f : (C(X,K)→L[K] K) →ₗᵢ[K] (C(Y,K)→L[K] K) :=
    compactDualMatchedBankIsometry ν ρ hν sν hρ T
  have hf : Injective f.toLinearMap := by
    intro a b h
    change f a=f b at h
    have hn : ‖a-b‖=0 := by
      rw [←f.norm_map (a-b),map_sub,h]
      have hz : f b-f b=0 := sub_self (f b)
      rw [hz]
      exact norm_zero
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  let l : (C(X,K)→L[K] K) ≃ₗ[K] (C(Y,K)→L[K] K) :=
    LinearEquiv.ofBijective f.toLinearMap
      ⟨hf,compactDualMatchedBankIsometry_surjective ν ρ hν sν hρ sρ T⟩
  exact ⟨l,f.norm_map⟩

end Cross

theorem compactDualMatchedBankEquiv_positive
    (ν : I→Measure X) [∀ i,(ν i).Regular] [∀ i,IsFiniteMeasure (ν i)]
    (ρ : I→Measure Y) [∀ i,(ρ i).Regular] [∀ i,IsFiniteMeasure (ρ i)]
    (hν : Pairwise (fun i j=>ν i ⟂ₘ ν j)) (sν : CompactDualSaturatedBank ν)
    (hρ : Pairwise (fun i j=>ρ i ⟂ₘ ρ j)) (sρ : CompactDualSaturatedBank ρ)
    (T : ∀ i,Lp ℝ 1 (ν i) ≃ₗᵢ[ℝ] Lp ℝ 1 (ρ i))
    (hT : ∀ i (p : Lp ℝ 1 (ν i)),0≤T i p ↔ 0≤p)
    (a : C(X,ℝ)→L[ℝ]ℝ) :
    CompactDualPositive (compactDualMatchedBankEquiv ν ρ hν sν hρ sρ T a) ↔
      CompactDualPositive a := by
  let x := compactDualBandCoordinates ν hν sν a
  have hx := (compactDualBandCoordinates_spec ν hν sν a).1
  have hx' : Summable (fun i=>‖T i (x i)‖) := by
    simpa only [LinearIsometryEquiv.norm_map] using hx
  change CompactDualPositive (compactDualBandAssembly ρ (fun i=>T i (x i))) ↔ CompactDualPositive a
  rw [compactDualBandAssembly_positive_iff ρ hρ sρ _ hx']
  rw [←(compactDualBandCoordinates_spec ν hν sν a).2,
    compactDualBandAssembly_positive_iff ν hν sν _ hx]
  exact forall_congr' fun i=>hT i (x i)

#print axioms compactDualMatchedBankEquiv
#print axioms compactDualMatchedBankEquiv_positive
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function Topology Ordinal
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open scoped ENNReal NNReal Topology BigOperators Cardinal
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1400000
universe u
variable (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
 [m : MeasurableSpace X] [BorelSpace X]

abbrev CompactDualInfiniteType := {κ : Cardinal.{u} // ℵ₀ ≤ κ}

def compactDualMaxTypeBank (κ : CompactDualInfiniteType.{u}) : Set (Measure X) :=
  (absoluteSingularRadon_bank_maximal_exists (X:=X) κ.1).choose

theorem compactDualMaxTypeBank_maximal (κ : CompactDualInfiniteType.{u}) :
    Maximal (·∈absoluteSingularRadonBanks X κ.1) (compactDualMaxTypeBank X κ) :=
  (absoluteSingularRadon_bank_maximal_exists (X:=X) κ.1).choose_spec

theorem compactDualMaxTypeBank_homogeneous (κ : CompactDualInfiniteType.{u}) (i : compactDualMaxTypeBank X κ) :
    IsProbabilityMeasure i.val ∧ i.val.Regular ∧ AbsoluteHomogeneousLaw i.val κ.1 :=
  (compactDualMaxTypeBank_maximal X κ).prop.1 i.prop

theorem compactDual_replica_exists (κ : CompactDualInfiniteType.{u}) (i : compactDualMaxTypeBank X κ) :
    ∃ R : ℕ→Measure X,
      (∀ n,IsProbabilityMeasure (R n) ∧ (R n).Regular ∧ R n≪i.val ∧
        RelativelyHomogeneous (large:=m) (R n) ⊥ univ κ.1) ∧
      Pairwise (fun j k=>R j ⟂ₘ R k) ∧ i.val≪Measure.sum R := by
  obtain ⟨p,r,h⟩ := compactDualMaxTypeBank_homogeneous X κ i
  let _ := p
  let _ := r
  exact compactDual_positive_type_replicate i.val κ.1 (Cardinal.aleph0_pos.trans_le κ.2)
    ((absoluteHomogeneousLaw_iff_relative_bottom i.val).mp h)

def compactDualReplica (κ : CompactDualInfiniteType.{u}) (i : compactDualMaxTypeBank X κ) :
    ℕ→Measure X := (compactDual_replica_exists X κ i).choose

theorem compactDualReplica_spec (κ : CompactDualInfiniteType.{u}) (i : compactDualMaxTypeBank X κ) :
    (∀ n,IsProbabilityMeasure (compactDualReplica X κ i n) ∧ (compactDualReplica X κ i n).Regular ∧
      compactDualReplica X κ i n≪i.val ∧
      RelativelyHomogeneous (large:=m) (compactDualReplica X κ i n) ⊥ univ κ.1) ∧
    Pairwise (fun j k=>compactDualReplica X κ i j ⟂ₘ compactDualReplica X κ i k) ∧
    i.val≪Measure.sum (compactDualReplica X κ i) :=
  (compactDual_replica_exists X κ i).choose_spec

def CompactDualAllBankIndex :=
  X ⊕ (Σ κ : CompactDualInfiniteType.{u}, ↥(compactDualMaxTypeBank X κ) × ℕ)

def compactDualAllBank : CompactDualAllBankIndex X→Measure X
  | .inl x => Measure.dirac x
  | .inr ⟨κ,i,n⟩ => compactDualReplica X κ i n

instance compactDualAllBank_prob (i : CompactDualAllBankIndex X) :
    IsProbabilityMeasure (compactDualAllBank X i) := by
  rcases i with x|⟨κ,j,n⟩
  · change IsProbabilityMeasure (Measure.dirac x)
    infer_instance
  · exact ((compactDualReplica_spec X κ j).1 n).1

omit [CompactSpace X] in
theorem compactDual_dirac_regular (x : X) : (Measure.dirac x).Regular := by
  let _ : (Measure.dirac x).InnerRegular := ⟨by
    intro A hA t ht
    have hx : x∈A := by
      by_contra nh
      have hz : Measure.dirac x A=0 := by simp [Measure.dirac_apply' _ hA,nh]
      exact not_lt_zero (hz ▸ ht)
    refine ⟨{x},Set.singleton_subset_iff.mpr hx,isCompact_singleton,?_⟩
    have hA1 : Measure.dirac x A=1 := by simp [Measure.dirac_apply' _ hA,hx]
    simpa [hA1] using ht⟩
  infer_instance

instance compactDualAllBank_regular (i : CompactDualAllBankIndex X) :
    (compactDualAllBank X i).Regular := by
  rcases i with x|⟨κ,j,n⟩
  · exact compactDual_dirac_regular X x
  · exact ((compactDualReplica_spec X κ j).1 n).2.1

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X] in
theorem compactDual_supported_singleton_has_zero_type (W : Measure X) (x : X)
    (hz : ∀ᵐ y∂W,y=x) :
    relativeMeasuredType (large:=m) W ⊥ univ=0 := by
  have gen : RelativeGenerators (large:=m) W ⊥ univ ∅ := by
    refine ⟨by simp,?_⟩
    intro A _ _
    by_cases hx : x∈A
    · refine ⟨univ,@MeasurableSet.univ X (BankField ⊥ ∅),?_⟩
      filter_upwards [hz] with y hy
      simp [hy,hx]
    · refine ⟨∅,@MeasurableSet.empty X (BankField ⊥ ∅),?_⟩
      filter_upwards [hz] with y hy
      simp [hy,hx]
  refine le_antisymm ?_ zero_le
  exact (relativeMeasuredType_min (large:=m) W ⊥ univ).2 ⟨∅,gen,Cardinal.mk_eq_zero _⟩

omit [CompactSpace X] in
theorem compactDual_dirac_type_zero (x : X) :
    RelativelyHomogeneous (large:=m) (Measure.dirac x) ⊥ univ 0 := by
  refine ⟨MeasurableSet.univ,by simp,?_⟩
  intro D _ mD _
  rw [← relativeMeasuredType_restrict (Measure.dirac x) ⊥ mD]
  apply compactDual_supported_singleton_has_zero_type X ((Measure.dirac x).restrict D) x
  apply ae_mono Measure.restrict_le_self
  rw [ae_dirac_eq]
  simp

omit [CompactSpace X] in
theorem compactDual_dirac_singular_positive_type (x : X) (μ : Measure X)
    (κ : CompactDualInfiniteType.{u}) [IsFiniteMeasure μ]
    (h : RelativelyHomogeneous (large:=m) μ ⊥ univ κ.1) :
    Measure.dirac x ⟂ₘ μ := by
  have hn : μ {x}=0 := by
    by_contra ht
    let W := μ.restrict {x}
    have hm : MeasurableSet ({x} : Set X) := MeasurableSet.singleton x
    have ht' : W univ≠0 := by rwa [Measure.restrict_apply_univ]
    have H : RelativelyHomogeneous (large:=m) μ ⊥ ({x} : Set X) κ.1 :=
      ⟨hm,ht,fun D _ mD hD=>h.2.2 D (subset_univ _) mD hD⟩
    have hw := H.restrict
    have hxW : ∀ᵐ y∂W,y=x := (ae_restrict_mem hm).mono fun _ hy=>mem_singleton_iff.mp hy
    have ht0 := compactDual_supported_singleton_has_zero_type X W x hxW
    rw [hw.2.2 univ subset_rfl MeasurableSet.univ ht'] at ht0
    exact (not_le_of_gt Cardinal.aleph0_pos) (κ.2.trans ht0.le)
  exact ⟨({x} : Set X)ᶜ,(MeasurableSet.singleton x).compl,by simp,by simpa using hn⟩

theorem compactDualAllBank_pairwise :
    Pairwise (fun i j=>compactDualAllBank X i ⟂ₘ compactDualAllBank X j) := by
  rintro (x|⟨κ,i,n⟩) (y|⟨γ,j,p⟩) h
  · have hn : x≠y := fun e=>h (congrArg Sum.inl e)
    change Measure.dirac x ⟂ₘ Measure.dirac y
    refine ⟨{y},MeasurableSet.singleton y,?_,by simp⟩
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton y),hn]
  · change Measure.dirac x ⟂ₘ compactDualReplica X γ j p
    let _ := ((compactDualReplica_spec X γ j).1 p).1
    exact compactDual_dirac_singular_positive_type X x _ _ ((compactDualReplica_spec X γ j).1 p).2.2.2
  · change compactDualReplica X κ i n ⟂ₘ Measure.dirac y
    let _ := ((compactDualReplica_spec X κ i).1 n).1
    exact (compactDual_dirac_singular_positive_type X y _ _ ((compactDualReplica_spec X κ i).1 n).2.2.2).symm
  · change compactDualReplica X κ i n ⟂ₘ compactDualReplica X γ j p
    let _ := ((compactDualReplica_spec X κ i).1 n).1
    let _ := ((compactDualReplica_spec X γ j).1 p).1
    by_cases hκ : κ=γ
    · subst γ
      by_cases hi : i=j
      · subst j
        have hn : n≠p := fun e=>h (by subst p;rfl)
        exact (compactDualReplica_spec X κ i).2.1 hn
      · have he : i.val≠j.val := fun e=>hi (Subtype.ext e)
        exact ((compactDualMaxTypeBank_maximal X κ).prop.2 i.prop j.prop he).mono_ac
          ((compactDualReplica_spec X κ i).1 n).2.2.1 ((compactDualReplica_spec X κ j).1 p).2.2.1
    · exact distinct_homogeneous_types_singular _ _ ⊥
        ((compactDualReplica_spec X κ i).1 n).2.2.2 ((compactDualReplica_spec X γ j).1 p).2.2.2
        (fun e=>hκ (Subtype.ext e))

theorem compactDualAllBank_saturated : CompactDualSaturatedBank (compactDualAllBank X) := by
  intro μ _ _ hn
  obtain ⟨D,_,κ,hD⟩ := exists_positive_homogeneous_restriction (large:=m) μ ⊥ MeasurableSet.univ
    (fun e=>hn (Measure.measure_univ_eq_zero.mp e))
  let W := μ.restrict D
  have hw : W univ≠0 := by rw [Measure.restrict_apply_univ]; exact hD.2.1
  let _ : IsFiniteMeasure W := isFiniteMeasure_of_le μ Measure.restrict_le_self
  let _ : W.Regular := regular_of_le_finite_regular (σ:=W) Measure.restrict_le_self
  let R := (W univ)⁻¹ • W
  have ha : R≪W := Measure.AbsolutelyContinuous.rfl.smul_left _
  have hb : W≪R := Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top W univ))
  let _ : IsProbabilityMeasure R := ⟨by
    change ((W univ)⁻¹ • W) univ=1
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hw (measure_ne_top _ _)]⟩
  let _ : R.Regular := ordinary_finite_regular_of_ac ha
  have hR : RelativelyHomogeneous (large:=m) R ⊥ univ κ := hD.restrict.equivalent hb ha
  have hAC : R≪μ := ha.trans Measure.restrict_le_self.absolutelyContinuous
  by_contra! hz
  rcases homogeneous_type_zero_or_infinite hR with h|hi
  · obtain ⟨x,ex⟩ := compactDual_bottom_zero_dirac R (h ▸ hR)
    have hself : R ⟂ₘ Measure.dirac x :=
      (hz (Sum.inl x)).mono_ac hAC Measure.AbsolutelyContinuous.rfl
    rw [←ex] at hself
    exact hR.2.1 ((Measure.MutuallySingular.self_iff R).mp hself |> fun e=>by simp [e])
  · let γ : CompactDualInfiniteType.{u} := ⟨κ,hi⟩
    have HA : R∈absoluteHomogeneousRadonClass X γ.1 :=
      ⟨inferInstance,inferInstance,(absoluteHomogeneousLaw_iff_relative_bottom R).mpr hR⟩
    obtain ⟨i,hi⟩ := maximal_absoluteSingularRadon_bank_detects (compactDualMaxTypeBank_maximal X γ) HA
    have hs : R ⟂ₘ Measure.sum (compactDualReplica X γ i) :=
      Measure.MutuallySingular.sum_right.2 fun n=>
        (hz (Sum.inr ⟨γ,i,n⟩)).mono_ac hAC Measure.AbsolutelyContinuous.rfl
    exact hi (hs.mono_ac Measure.AbsolutelyContinuous.rfl (compactDualReplica_spec X γ i).2.2)

#print axioms compactDualAllBank_pairwise
#print axioms compactDualAllBank_saturated
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Function
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open scoped ENNReal NNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1400000
universe u uk
variable {X Y : Type u}
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [mx : MeasurableSpace X] [BorelSpace X]
 [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [my : MeasurableSpace Y] [BorelSpace Y]

theorem compactDual_countable_replicated_multiplicity (c : Cardinal.{u}) :
    c * ℵ₀=if normalizedMaharamMultiplicity c=0 then 0 else max (normalizedMaharamMultiplicity c) ℵ₀ := by
  by_cases h0 : c=0
  · simp [h0,normalizedMaharamMultiplicity]
  rw [Cardinal.mul_eq_max_of_aleph0_le_right h0 le_rfl]
  by_cases h : c≤ℵ₀
  · simp [normalizedMaharamMultiplicity,h0,h]
  · simp [normalizedMaharamMultiplicity,h0,h]

def compactDualMatchedIndex (hPt : #X = #Y)
    (hM : ∀κ : Cardinal.{u}, ℵ₀≤κ →
      absoluteRadonMaharamMultiplicity X κ=absoluteRadonMaharamMultiplicity Y κ) :
    CompactDualAllBankIndex X ≃ CompactDualAllBankIndex Y := by
  let E : X ≃ Y := Classical.choice (Cardinal.eq.mp hPt)
  have h (κ : CompactDualInfiniteType.{u}) :
      Nonempty ((↥(compactDualMaxTypeBank X κ)×ℕ) ≃ (↥(compactDualMaxTypeBank Y κ)×ℕ)) := by
    have hκ := hM κ.1 κ.2
    rw [absoluteRadonMaharamMultiplicity_eq_maximal_bank (compactDualMaxTypeBank_maximal X κ),
      absoluteRadonMaharamMultiplicity_eq_maximal_bank (compactDualMaxTypeBank_maximal Y κ)] at hκ
    apply Cardinal.eq.mp
    simp only [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero,
      compactDual_countable_replicated_multiplicity,hκ]
  exact Equiv.sumCongr E (Equiv.sigmaCongrRight fun κ=>Classical.choice (h κ))

theorem compactDualMatchedIndex_same_type (hPt : #X = #Y)
    (hM : ∀κ : Cardinal.{u}, ℵ₀≤κ →
      absoluteRadonMaharamMultiplicity X κ=absoluteRadonMaharamMultiplicity Y κ)
    (i : CompactDualAllBankIndex X) :
    ∃ κ : Cardinal.{u},
      RelativelyHomogeneous (large:=mx) (compactDualAllBank X i) ⊥ univ κ ∧
      RelativelyHomogeneous (large:=my) (compactDualAllBank Y (compactDualMatchedIndex hPt hM i)) ⊥ univ κ := by
  rcases i with x|⟨κ,j,n⟩
  · refine ⟨0,compactDual_dirac_type_zero X x,?_⟩
    exact compactDual_dirac_type_zero Y (Classical.choice (Cardinal.eq.mp hPt) x)
  · refine ⟨κ.1,((compactDualReplica_spec X κ j).1 n).2.2.2,?_⟩
    let i' := compactDualMatchedIndex hPt hM (Sum.inr ⟨κ,j,n⟩)
    have hi' : ∃ t : ↥(compactDualMaxTypeBank Y κ)×ℕ,i'=Sum.inr ⟨κ,t⟩ := by
      unfold i' compactDualMatchedIndex
      exact ⟨_,rfl⟩
    obtain ⟨t,e⟩ := hi'
    change RelativelyHomogeneous (large:=my) (compactDualAllBank Y i') ⊥ univ κ.1
    rw [e]
    exact ((compactDualReplica_spec Y κ t.1).1 t.2).2.2.2

theorem compactDual_type_invariants_give_isometry
    {𝕜 : Type uk} [RCLike 𝕜] [SecondCountableTopology 𝕜]
    (hPt : #X = #Y) (hM : ∀κ : Cardinal.{u}, ℵ₀≤κ →
      absoluteRadonMaharamMultiplicity X κ=absoluteRadonMaharamMultiplicity Y κ) :
    Nonempty ((C(X,𝕜)→L[𝕜] 𝕜) ≃ₗᵢ[𝕜] (C(Y,𝕜)→L[𝕜] 𝕜)) := by
  let e := compactDualMatchedIndex hPt hM
  let ν := compactDualAllBank X
  let ρ (i : CompactDualAllBankIndex X) := compactDualAllBank Y (e i)
  let (i : CompactDualAllBankIndex X) : IsFiniteMeasure (ν i) := by dsimp [ν]; infer_instance
  let (i : CompactDualAllBankIndex X) : IsFiniteMeasure (ρ i) := by dsimp [ρ]; infer_instance
  let (i : CompactDualAllBankIndex X) : (ν i).Regular := by dsimp [ν]; infer_instance
  let (i : CompactDualAllBankIndex X) : (ρ i).Regular := by dsimp [ρ]; infer_instance
  have hρ : Pairwise (fun i j=>ρ i ⟂ₘ ρ j) :=
    fun i j h=>(compactDualAllBank_pairwise Y) (fun a=>h (e.injective a))
  have sρ : CompactDualSaturatedBank ρ := by
    intro μ _ _ hn
    obtain ⟨j,hj⟩ := compactDualAllBank_saturated Y μ hn
    refine ⟨e.symm j,?_⟩
    simpa [ρ,Equiv.apply_symm_apply] using hj
  have H (i : CompactDualAllBankIndex X) : Nonempty (Lp 𝕜 1 (ν i) ≃ₗᵢ[𝕜] Lp 𝕜 1 (ρ i)) := by
    obtain ⟨κ,h,h'⟩ := compactDualMatchedIndex_same_type hPt hM i
    exact same_bottom_relative_type_actual_l1_isometric _ _ κ h h'
  exact ⟨compactDualMatchedBankEquiv ν ρ (compactDualAllBank_pairwise X)
    (compactDualAllBank_saturated X) hρ sρ (fun i=>Classical.choice (H i))⟩

theorem compactDual_type_invariants_give_real_lattice_isometry
    (hPt : #X = #Y) (hM : ∀κ : Cardinal.{u}, ℵ₀≤κ →
      absoluteRadonMaharamMultiplicity X κ=absoluteRadonMaharamMultiplicity Y κ) :
    ∃ T : (C(X,ℝ)→L[ℝ]ℝ) ≃ₗᵢ[ℝ] (C(Y,ℝ)→L[ℝ]ℝ),
      ∀ f,CompactDualPositive (T f) ↔ CompactDualPositive f := by
  let e := compactDualMatchedIndex hPt hM
  let ν := compactDualAllBank X
  let ρ (i : CompactDualAllBankIndex X) := compactDualAllBank Y (e i)
  let (i : CompactDualAllBankIndex X) : IsFiniteMeasure (ν i) := by dsimp [ν]; infer_instance
  let (i : CompactDualAllBankIndex X) : IsFiniteMeasure (ρ i) := by dsimp [ρ]; infer_instance
  let (i : CompactDualAllBankIndex X) : (ν i).Regular := by dsimp [ν]; infer_instance
  let (i : CompactDualAllBankIndex X) : (ρ i).Regular := by dsimp [ρ]; infer_instance
  have hρ : Pairwise (fun i j=>ρ i ⟂ₘ ρ j) :=
    fun i j h=>(compactDualAllBank_pairwise Y) (fun a=>h (e.injective a))
  have sρ : CompactDualSaturatedBank ρ := by
    intro μ _ _ hn
    obtain ⟨j,hj⟩ := compactDualAllBank_saturated Y μ hn
    refine ⟨e.symm j,?_⟩
    simpa [ρ,Equiv.apply_symm_apply] using hj
  have H (i : CompactDualAllBankIndex X) : ∃ e : Lp ℝ 1 (ν i) ≃ₗᵢ[ℝ] Lp ℝ 1 (ρ i),
      ∀ f,0≤e f ↔ 0≤f := by
    obtain ⟨κ,h,h'⟩ := compactDualMatchedIndex_same_type hPt hM i
    exact same_bottom_relative_type_actual_real_l1_lattice_isometric _ _ κ h h'
  choose T hT using H
  exact ⟨compactDualMatchedBankEquiv ν ρ (compactDualAllBank_pairwise X)
    (compactDualAllBank_saturated X) hρ sρ T,
    compactDualMatchedBankEquiv_positive ν ρ (compactDualAllBank_pairwise X)
      (compactDualAllBank_saturated X) hρ sρ T hT⟩

#print axioms compactDual_type_invariants_give_isometry
#print axioms compactDual_type_invariants_give_real_lattice_isometry
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Function Topology Filter
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section CompactBanachCardinality
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

theorem compact_finite_point_interpolation {n : ℕ} (x : Fin n→X) (hx : Injective x) :
    ∃ E : (Fin n→𝕜) →ₗ[𝕜] C(X,𝕜), ∀ f i, E f (x i)=f i := by
  classical
  have cut (j : Fin n) : ∃ ψ : C(X,ℝ),∀ i,ψ (x i)=(if i=j then 1 else 0) := by
    let A := x '' {i | i≠j}
    have hA : A.Finite := (Set.toFinite {i : Fin n | i≠j}).image x
    have hdis : Disjoint ({x j} : Set X) A := Set.disjoint_singleton_left.mpr (by
      rintro ⟨i,hi,he⟩
      exact hi (hx he))
    obtain ⟨ψ,hψ₁,hψ₀,_,_⟩ := exists_continuous_one_zero_of_isCompact
      isCompact_singleton hA.isClosed hdis
    refine ⟨ψ,fun i=>?_⟩
    by_cases h : i=j
    · subst i
      simpa only [ite_true,Pi.one_apply] using hψ₁ (mem_singleton _)
    · simpa only [ite_eq_right h,Pi.zero_apply] using hψ₀ (show x i∈A from mem_image_of_mem _ h)
  choose ψ hψ using cut
  let φ (j : Fin n) : C(X,𝕜) := ⟨fun y=>(ψ j y:𝕜),RCLike.continuous_ofReal.comp (ψ j).continuous⟩
  have hφ (i j : Fin n) : φ j (x i)=(if i=j then 1 else 0) := by
    change (ψ j (x i):𝕜)=_
    rw [hψ]
    split <;> simp_all
  let E : (Fin n→𝕜) →ₗ[𝕜] C(X,𝕜) :=
    { toFun := fun f=>∑ j, f j • φ j
      map_add' := by
        intro f g
        simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro a f
        simp only [Pi.smul_apply,smul_eq_mul,←mul_smul,Finset.smul_sum,RingHom.id_apply] }
  refine ⟨E,fun f i=>?_⟩
  change (∑ j, f j • φ j) (x i)=f i
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,hφ,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem finite_guest_points_le_finite_host_card
    [Fintype Y] {n : ℕ} (x : Fin n→X) (hx : Injective x)
    (T : C(X,𝕜) →L[𝕜] C(Y,𝕜)) (hT : Injective T) : n≤Fintype.card Y := by
  obtain ⟨E,hE⟩ := compact_finite_point_interpolation (𝕜:=𝕜) x hx
  have hEi : Injective E := by
    intro f g h
    funext i
    rw [←hE f i,←hE g i,h]
  let J : C(Y,𝕜) →ₗ[𝕜] (Y→𝕜) :=
    { toFun := fun f=>f
      map_add' := fun _ _=>rfl
      map_smul' := fun _ _=>rfl }
  have hJ : Injective J := ContinuousMap.coe_injective
  have hh := LinearMap.finrank_le_finrank_of_injective (f:=J.comp (T.toLinearMap.comp E))
    (hJ.comp (hT.comp hEi))
  simpa [Module.finrank_pi_fintype] using hh

theorem finite_compact_host_admits_injection_of_points
    [Finite Y] (T : C(X,𝕜) →L[𝕜] C(Y,𝕜)) (hT : Injective T) :
    Nonempty (X↪Y) := by
  classical
  letI := Fintype.ofFinite Y
  have hX : Finite X := by
    by_contra h
    letI : Infinite X := not_finite_iff_infinite.mp h
    let n := Fintype.card Y+1
    let j : Fin n→X := fun i=>Infinite.natEmbedding X i.val
    have hj : Injective j := fun _ _ h=>Fin.ext ((Infinite.natEmbedding X).injective h)
    have H := finite_guest_points_le_finite_host_card j hj T hT
    exact (Nat.not_succ_le_self _) H
  letI : Finite X := hX
  letI := Fintype.ofFinite X
  have hh := finite_guest_points_le_finite_host_card (Fintype.equivFin X).symm
    (Fintype.equivFin X).symm.injective T hT
  exact Function.Embedding.nonempty_of_card_le hh

#print axioms compact_finite_point_interpolation
#print axioms finite_compact_host_admits_injection_of_points
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]

theorem infinite_compact_host_point_cardinality_from_signed_atoms [Infinite Y]
    (T : C(X,𝕜) →L[𝕜] C(Y,𝕜)) {b : ℝ≥0} (hb₁ : 1≤b) (hNorm : ‖T‖≤1)
    (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖) : Nonempty (X↪Y) := by
  classical
  obtain ⟨hP,hQ,_⟩ := printed_signed_atom_transport T hb₁ hNorm hb
  choose g hg using hP
  let P (y : Y) : Set X := {x | g x=y}
  let n := ⌊(b:ℝ)⌋₊
  have hCap (y : Y) : (P y).encard≤(n:ℕ∞) := by
    apply le_trans (Set.encard_le_encard ?_) (hQ y)
    intro x hx
    change g x=y at hx
    rw [←hx]
    exact hg x
  have hSlot (y : Y) : Nonempty (P y ↪ Fin n) := by
    obtain ⟨hf,hc⟩ := Set.encard_le_coe_iff_finite_ncard_le.mp (hCap y)
    letI : Finite ↥(P y) := hf.to_subtype
    letI := Fintype.ofFinite ↥(P y)
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Set.ncard_eq_toFinset_card',Set.toFinset_card,Fintype.card_fin] using hc
  let slot (y : Y) := Classical.choice (hSlot y)
  let j₀ : X ↪ (Σ y : Y, P y) :=
    ⟨fun x=>⟨g x,⟨x,rfl⟩⟩,fun x y h=>congrArg (fun u : (Σ y : Y, P y)=>u.2.val) h⟩
  let j₁ : (Σ y : Y, P y) ↪ (Σ _ : Y, ℕ) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl Y) (fun y=>
      ⟨fun x=>(slot y x).val,fun _ _ h=>(slot y).injective (Fin.ext h)⟩)
  let i : X ↪ (Y×ℕ) := j₀.trans (j₁.trans (Equiv.sigmaEquivProd Y ℕ).toEmbedding)
  have hCard : Cardinal.mk (Y×ℕ)=Cardinal.mk Y := by
    rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero,
      Cardinal.mk_mul_aleph0_eq]
  let e : (Y×ℕ) ≃ Y := Classical.choice (Cardinal.eq.mp hCard)
  exact ⟨i.trans e.toEmbedding⟩

/-- First literal clause of Corollary 11.9.4, with no multiplicity or
Banach-dual conclusion asserted in this declaration. -/
theorem compact_banach_isomorphic_embedding_point_cardinality
    (T : C(X,𝕜) →L[𝕜] C(Y,𝕜)) (b : ℝ≥0)
    (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖) : Nonempty (X↪Y) := by
  classical
  have hT : Injective T := by
    intro f g hfg
    have H := hb (f-g)
    rw [map_sub,hfg] at H
    have hg : T g-T g=0 := sub_self (T g)
    rw [hg,norm_zero,mul_zero] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
  by_cases hY : Finite Y
  · letI := hY
    exact finite_compact_host_admits_injection_of_points T hT
  · letI : Infinite Y := not_finite_iff_infinite.mp hY
    let r : ℝ := ‖T‖+1
    have hr : 0<r := by dsimp [r]; positivity
    let S : C(X,𝕜) →L[𝕜] C(Y,𝕜) := (((r⁻¹:ℝ):𝕜)) • T
    let c : ℝ≥0 := max 1 ((b:ℝ)*r).toNNReal
    have hc₀ : 1≤c := le_max_left _ _
    have hSNorm : ‖S‖≤1 := by
      change ‖(((r⁻¹:ℝ):𝕜)) • T‖≤1
      rw [norm_smul,RCLike.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      rw [←div_eq_inv_mul,div_le_one hr]
      dsimp [r]
      linarith
    have hc (f : C(X,𝕜)) : ‖f‖≤(c:ℝ)*‖S f‖ := by
      have hB : (b:ℝ)*r≤(c:ℝ) := by
        have H : ((b:ℝ)*r).toNNReal≤c := le_max_right _ _
        exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast H)
      have hEq : ‖S f‖=r⁻¹*‖T f‖ := by
        change ‖(((r⁻¹:ℝ):𝕜)) • T f‖=_
        rw [norm_smul,RCLike.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc
        ‖f‖≤(b:ℝ)*‖T f‖ := hb f
        _=((b:ℝ)*r)*‖S f‖ := by rw [hEq]; field_simp
        _≤(c:ℝ)*‖S f‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
    exact infinite_compact_host_point_cardinality_from_signed_atoms S hc₀ hSNorm hc

#print axioms compact_banach_isomorphic_embedding_point_cardinality
end CompactBanachCardinality
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Function
open scoped ENNReal NNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1400000
universe u uk
variable {X Y : Type u}
 [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
 [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem printed_dp41_isomorphic_embedding_invariants
    {𝕜 : Type uk} [RCLike 𝕜] (T : C(X,𝕜) →L[𝕜] C(Y,𝕜)) (b : ℝ≥0)
    (hb : ∀ f,‖f‖≤(b:ℝ)*‖T f‖) :
    #X ≤ #Y ∧ ∀κ : Cardinal.{u},ℵ₀≤κ →
      absoluteRadonMaharamMultiplicity X κ≤absoluteRadonMaharamMultiplicity Y κ := by
  let _ : MeasurableSpace (X×Y) := borel _
  let _ : BorelSpace (X×Y) := ⟨rfl⟩
  refine ⟨?_,fun κ _=>compact_banach_isomorphic_embedding_absolute_maharam_multiplicity T b hb κ⟩
  exact Cardinal.mk_le_of_injective (compact_banach_isomorphic_embedding_point_cardinality T b hb).some.injective

theorem printed_dp41_isomorphism_equal_invariants
    {𝕜 : Type uk} [RCLike 𝕜] (T : C(X,𝕜) ≃L[𝕜] C(Y,𝕜)) :
    #X = #Y ∧ ∀κ : Cardinal.{u},ℵ₀≤κ →
      absoluteRadonMaharamMultiplicity X κ=absoluteRadonMaharamMultiplicity Y κ := by
  let b := ‖T.symm.toContinuousLinearMap‖₊
  let c := ‖T.toContinuousLinearMap‖₊
  have hb (f : C(X,𝕜)) : ‖f‖≤(b:ℝ)*‖T.toContinuousLinearMap f‖ := by
    simpa [b] using T.symm.toContinuousLinearMap.le_opNorm (T f)
  have hc (f : C(Y,𝕜)) : ‖f‖≤(c:ℝ)*‖T.symm.toContinuousLinearMap f‖ := by
    simpa [c] using T.toContinuousLinearMap.le_opNorm (T.symm f)
  have p := printed_dp41_isomorphic_embedding_invariants T.toContinuousLinearMap b hb
  have q := printed_dp41_isomorphic_embedding_invariants T.symm.toContinuousLinearMap c hc
  exact ⟨le_antisymm p.1 q.1,fun κ hκ=>le_antisymm (p.2 κ hκ) (q.2 κ hκ)⟩

theorem printed_dp41_actual_dual_isometry
    {𝕜 : Type uk} [RCLike 𝕜] [SecondCountableTopology 𝕜] (T : C(X,𝕜) ≃L[𝕜] C(Y,𝕜)) :
    Nonempty ((C(X,𝕜)→L[𝕜]𝕜) ≃ₗᵢ[𝕜] (C(Y,𝕜)→L[𝕜]𝕜)) := by
  obtain ⟨h,hm⟩ := printed_dp41_isomorphism_equal_invariants T
  exact compactDual_type_invariants_give_isometry h hm

theorem printed_dp41_actual_real_dual_lattice_isometry (T : C(X,ℝ) ≃L[ℝ] C(Y,ℝ)) :
    ∃ E : (C(X,ℝ)→L[ℝ]ℝ) ≃ₗᵢ[ℝ] (C(Y,ℝ)→L[ℝ]ℝ),
    ∀ f g, CompactDualPositive (E g-E f) ↔ CompactDualPositive (g-f) := by
  obtain ⟨h,hm⟩ := printed_dp41_isomorphism_equal_invariants T
  obtain ⟨E,hE⟩ := compactDual_type_invariants_give_real_lattice_isometry h hm
  refine ⟨E,fun f g=>?_⟩
  have hsub : E (g-f)=E g-E f := map_sub E.toLinearEquiv.toLinearMap g f
  rw [←hsub]
  exact hE (g-f)

theorem printed_dp41_actual_complex_dual_isometry (T : C(X,ℂ) ≃L[ℂ] C(Y,ℂ)) :
    Nonempty ((C(X,ℂ)→L[ℂ]ℂ) ≃ₗᵢ[ℂ] (C(Y,ℂ)→L[ℂ]ℂ)) :=
  printed_dp41_actual_dual_isometry T

#print axioms printed_dp41_actual_complex_dual_isometry
#print axioms printed_dp41_isomorphic_embedding_invariants
#print axioms printed_dp41_actual_dual_isometry
#print axioms printed_dp41_actual_real_dual_lattice_isometry
end
end InvariantsAndUniversality.MeasureGeometry
