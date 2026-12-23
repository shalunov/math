module
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import OptimalDomination
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public section
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section FinitePosterior
universe u v
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]

structure FullFiniteDecisionPrior (I : Type*) [Fintype I] where
  weight : I → ℝ≥0
  positive : ∀ i,0<weight i
  sum_one : ∑ i,weight i=1

def finitePosteriorSet (I : Type*) [Fintype I] : Set (I→ℝ) :=
  {x | (∀ i,0≤x i) ∧ ∑ i,x i=1}

abbrev FinitePosteriorSimplex (I : Type*) [Fintype I] :=
  ↥(finitePosteriorSet I)

theorem measurableSet_finitePosteriorSet : MeasurableSet (finitePosteriorSet I) := by
  rw [show finitePosteriorSet I=((⋂ i : I,{x : I→ℝ | 0≤x i}) ∩
    {x : I→ℝ | (∑i,x i)=1}) from by ext x; simp [finitePosteriorSet]]
  refine (MeasurableSet.iInter (fun i=>measurableSet_le measurable_const (measurable_pi_apply i))).inter ?_
  exact measurableSet_eq_fun (Finset.measurable_sum _ (fun i _=>measurable_pi_apply i)) measurable_const

instance : StandardBorelSpace (FinitePosteriorSimplex I) :=
  measurableSet_finitePosteriorSet.standardBorel

local instance finiteDecisionLabelMeasurable : MeasurableSpace I := ⊤
local instance : DiscreteMeasurableSpace I := ⟨fun _=> trivial⟩

variable {X : Type v} [MeasurableSpace X]
variable (π : FullFiniteDecisionPrior I) (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]

def posteriorReference : Measure X := ∑ i, (π.weight i : ℝ≥0∞) • P i

instance posteriorReference_probability : IsProbabilityMeasure (posteriorReference π P) := by
  constructor
  rw [posteriorReference,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
    ← ENNReal.ofNNReal_finsetSum,π.sum_one,ENNReal.coe_one]

/-- The actual joint law of the observation and the finite state label. -/
def posteriorStateJoint : Measure (X×I) :=
  ∑ i, ((π.weight i : ℝ≥0∞) • P i).map (fun x=>(x,i))

instance posteriorStateJoint_finite : IsFiniteMeasure (posteriorStateJoint π P) := by
  letI (i : I) : IsFiniteMeasure ((π.weight i : ℝ≥0∞) • P i) := ⟨by
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.coe_lt_top⟩
  letI (i : I) : IsFiniteMeasure (((π.weight i : ℝ≥0∞) • P i).map (fun x=>(x,i))) :=
    Measure.isFiniteMeasure_map _ _
  unfold posteriorStateJoint
  infer_instance

theorem posteriorStateJoint_rect (E : Set X) (hE : MeasurableSet E) (i : I) :
    posteriorStateJoint π P (E ×ˢ {i})=((π.weight i : ℝ≥0∞) • P i) E := by
  rw [posteriorStateJoint,Measure.finsetSum_apply]
  have hme (j : I) : Measurable (fun x : X=>(x,j)) := measurable_id.prodMk measurable_const
  rw [Finset.sum_eq_single i]
  · rw [Measure.map_apply (hme i) (hE.prod (measurableSet_singleton i))]
    congr
    ext x
    simp
  · intro j _ hj
    rw [Measure.map_apply (hme j) (hE.prod (measurableSet_singleton i))]
    have hpre : (fun x : X=>(x,j)) ⁻¹' (E×ˢ ({i}:Set I))=∅ := by
      ext x
      simp [hj]
    simp [hpre]
  · simp

theorem posteriorStateJoint_fst : (posteriorStateJoint π P).fst=posteriorReference π P := by
  ext1 E hE
  rw [Measure.fst_apply hE,posteriorReference,posteriorStateJoint,
    Measure.finsetSum_apply,Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _=>?_ 
  have hm : Measurable (fun x : X => (x,i)) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm (measurable_fst hE)]
  rfl

def posteriorLabelKernel : Kernel X I := (posteriorStateJoint π P).condKernel

instance posteriorLabelKernel_isMarkov : IsMarkovKernel (posteriorLabelKernel π P) := by
  unfold posteriorLabelKernel
  infer_instance

theorem posteriorLabelKernel_rect (E : Set X) (hE : MeasurableSet E) (i : I) :
    (∫⁻ x in E,posteriorLabelKernel π P x {i} ∂posteriorReference π P)=((π.weight i : ℝ≥0∞) • P i) E := by
  rw [← posteriorStateJoint_fst,← Measure.compProd_apply_prod hE (measurableSet_singleton i)]
  rw [posteriorLabelKernel,(posteriorStateJoint π P).disintegrate (posteriorStateJoint π P).condKernel]
  exact posteriorStateJoint_rect π P E hE i

theorem posteriorLabelKernel_singleton_sum (x : X) :
    ∑ i,posteriorLabelKernel π P x {i}=1 := by
  have hd : Pairwise (Disjoint on (fun i : I=>({i}:Set I))) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr hij
  have hs := measure_iUnion (μ := posteriorLabelKernel π P x) hd (fun i=>measurableSet_singleton i)
  have e : (⋃ i : I,({i}:Set I))=univ := by ext i; simp
  rw [e,measure_univ,tsum_fintype] at hs
  exact hs.symm

/-- Genuine posterior, pointwise in the simplex even at the Markov
default on a reference-null observation. -/
def finitePosteriorReadout (x : X) : FinitePosteriorSimplex I :=
  ⟨fun i=> (posteriorLabelKernel π P x {i}).toReal,
    fun _=>ENNReal.toReal_nonneg,by
      rw [← ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _),
        posteriorLabelKernel_singleton_sum π P x, ENNReal.toReal_one]⟩

theorem finitePosteriorReadout_measurable : Measurable (finitePosteriorReadout π P) := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro i
  exact (Kernel.measurable_coe (posteriorLabelKernel π P) (measurableSet_singleton i)).ennreal_toReal

theorem finitePosteriorReadout_weighted_density (i : I) :
    (posteriorReference π P).withDensity
      (fun x=>ENNReal.ofReal ((finitePosteriorReadout π P x).val i))=(π.weight i : ℝ≥0∞) • P i := by
  ext1 E hE
  rw [withDensity_apply _ hE]
  simp_rw [finitePosteriorReadout,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact posteriorLabelKernel_rect π P E hE i

#print axioms finitePosteriorReadout_measurable
#print axioms finitePosteriorReadout_weighted_density
end FinitePosterior
section GeneralPosteriorInverse
universe u v
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
variable (β : Measure X) [IsFiniteMeasure β] {r : X→Y} (hr : Measurable r)
include hr

theorem readout_tilt_map (g : Y→ℝ≥0∞) (hg : Measurable g) :
    (β.withDensity (g ∘ r)).map r=(β.map r).withDensity g := by
  ext1 E hE
  rw [Measure.map_apply hr hE,withDensity_apply _ (hr hE),withDensity_apply _ hE,
    setLIntegral_map hE hg hr]
  rfl

/-- Disintegrate the actual graph law; the same reverse physical channel
reconstructs every density that depends only on the readout. -/
theorem readout_reverse_kernel_all_tilts [StandardBorelSpace X] [Nonempty X] :
    ∃ k : Kernel Y X, IsMarkovKernel k ∧
      ∀ (g : Y→ℝ≥0∞), Measurable g →
        k ∘ₘ (β.map r).withDensity g=β.withDensity (g ∘ r) := by
  let m : X→Y×X := fun x=>(r x,x)
  have hm : Measurable m := hr.prodMk measurable_id
  let ρ := β.map m
  letI : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let k := ρ.condKernel
  letI : IsMarkovKernel k := inferInstanceAs (IsMarkovKernel ρ.condKernel)
  have hdis := ρ.disintegrate k
  have hfst : ρ.fst=β.map r := by
    unfold Measure.fst ρ
    rw [Measure.map_map measurable_fst hm]
    rfl
  refine ⟨k,inferInstance,fun g hg=>?_⟩
  ext1 E hE
  rw [Measure.bind_apply hE k.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul (β.map r) hg (Kernel.measurable_coe k hE),
    withDensity_apply _ hE]
  have hJ := Measure.setLIntegral_compProd (μ := ρ.fst) (κ := k)
    (f := fun z : Y×X => g z.1) (hg.comp measurable_fst) MeasurableSet.univ hE
  simp only [Measure.restrict_univ,lintegral_const,Measure.restrict_apply_univ] at hJ
  rw [hdis,hfst] at hJ
  change (∫⁻ y,(g y)*(k y E) ∂β.map r) = ∫⁻ x in E,g (r x) ∂β
  rw [← hJ,show ρ=β.map m from rfl]
  have hg' : Measurable (fun z : Y×X=>g z.1) := hg.comp measurable_fst
  rw [setLIntegral_map (MeasurableSet.univ.prod hE) hg' hm,
    show m ⁻¹' (univ×ˢ E)=E from by ext x; simp [m]]
end GeneralPosteriorInverse
section ExactFinitePosteriorFactors
universe u v
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
variable {X : Type v} [MeasurableSpace X]
variable (π : FullFiniteDecisionPrior I) (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]

def finitePosteriorLaw : Measure (FinitePosteriorSimplex I) :=
  (posteriorReference π P).map (finitePosteriorReadout π P)

instance : IsProbabilityMeasure (finitePosteriorLaw π P) := by
  constructor
  rw [finitePosteriorLaw,Measure.map_apply (finitePosteriorReadout_measurable π P)
    MeasurableSet.univ,preimage_univ,measure_univ]

def posteriorCoordWeight (i : I) (x : FinitePosteriorSimplex I) : ℝ≥0∞ :=
  ENNReal.ofReal (x.val i)

theorem posteriorCoordWeight_measurable (i : I) :
    Measurable (posteriorCoordWeight i) :=
  ((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal

theorem finitePosteriorLaw_weighted (i : I) :
    (finitePosteriorLaw π P).withDensity (posteriorCoordWeight i) =
      (π.weight i : ℝ≥0∞) • (P i).map (finitePosteriorReadout π P) := by
  rw [finitePosteriorLaw,
    ← readout_tilt_map (posteriorReference π P) (finitePosteriorReadout_measurable π P)
      (posteriorCoordWeight i) (posteriorCoordWeight_measurable i)]
  rw [show posteriorCoordWeight i ∘ finitePosteriorReadout π P =
    (fun x=>ENNReal.ofReal ((finitePosteriorReadout π P x).val i)) from rfl,
    finitePosteriorReadout_weighted_density π P i,
    Measure.map_smul _ (finitePosteriorReadout_measurable π P).aemeasurable]

theorem finitePosteriorLaw_barycenter_ENN (i : I) :
    (∫⁻ x,posteriorCoordWeight i x ∂finitePosteriorLaw π P)=(π.weight i:ℝ≥0∞) := by
  rw [← Measure.restrict_univ (μ := finitePosteriorLaw π P),← withDensity_apply _ MeasurableSet.univ,
    finitePosteriorLaw_weighted π P i,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (finitePosteriorReadout_measurable π P) MeasurableSet.univ,preimage_univ,measure_univ,
    mul_one]

theorem posteriorReadout_reports_state (i : I) :
    Kernel.deterministic (finitePosteriorReadout π P) (finitePosteriorReadout_measurable π P) ∘ₘ P i =
      (P i).map (finitePosteriorReadout π P) :=
  Measure.deterministic_comp_eq_map _

variable [StandardBorelSpace X]

theorem finitePosterior_experiment_reverse :
    ∃ k : Kernel (FinitePosteriorSimplex I) X, IsMarkovKernel k ∧
      ∀ i, k ∘ₘ ((P i).map (finitePosteriorReadout π P)) = P i := by
  haveI : Nonempty X := by
    by_contra h
    haveI : IsEmpty X := not_nonempty_iff.mp h
    have H : P (Classical.choice ‹Nonempty I›) univ=1 := measure_univ
    rw [show (univ : Set X)=∅ from Subsingleton.elim _ _,measure_empty] at H
    exact zero_ne_one H
  obtain ⟨k,hk,h⟩ := readout_reverse_kernel_all_tilts (posteriorReference π P)
    (finitePosteriorReadout_measurable π P)
  refine ⟨k,hk,fun i=>?_⟩
  have he := h (posteriorCoordWeight i) (posteriorCoordWeight_measurable i)
  change k ∘ₘ (finitePosteriorLaw π P).withDensity (posteriorCoordWeight i) =
    (posteriorReference π P).withDensity (fun x=>ENNReal.ofReal ((finitePosteriorReadout π P x).val i))
    at he
  rw [finitePosteriorLaw_weighted π P i,Measure.bind_smul _ _ k.aemeasurable,
    finitePosteriorReadout_weighted_density π P i] at he
  have hp0 : (π.weight i:ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ne_of_gt (π.positive i))
  have hScale := ENNReal.inv_mul_cancel hp0 ENNReal.coe_ne_top
  simpa only [smul_smul,hScale,one_smul] using congrArg
    (fun ν : Measure X => ((π.weight i:ℝ≥0∞)⁻¹) • ν) he

#print axioms posteriorReadout_reports_state
#print axioms finitePosteriorLaw_barycenter_ENN
#print axioms finitePosterior_experiment_reverse
end ExactFinitePosteriorFactors

section PosteriorCanonicalLaw
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Δ" => FinitePosteriorSimplex I

theorem posteriorCoordWeight_sum (x : Δ) : ∑ i,posteriorCoordWeight i x=1 := by
  have hx : ∀ i,0≤x.val i := x.property.1
  have hs : ∑ i,x.val i=1 := x.property.2
  simp only [posteriorCoordWeight,← ENNReal.ofReal_sum_of_nonneg (fun i _=>hx i),hs,ENNReal.ofReal_one]

theorem posterior_add_weighted_rows (sLaw : Measure Δ) :
    ∑ i,sLaw.withDensity (posteriorCoordWeight i)=sLaw := by
  ext1 E hE
  rw [Measure.finsetSum_apply]
  simp_rw [withDensity_apply _ hE]
  rw [← lintegral_finsetSum Finset.univ (fun i _=>posteriorCoordWeight_measurable i)]
  simp_rw [posteriorCoordWeight_sum,lintegral_one,Measure.restrict_apply_univ]

def PosteriorHasPrior (π : FullFiniteDecisionPrior I) (sLaw : Measure Δ) : Prop :=
  ∀ i, (∫⁻ x,posteriorCoordWeight i x ∂sLaw)=(π.weight i:ℝ≥0∞)

def posteriorCanonicalRows (π : FullFiniteDecisionPrior I) (sLaw : Measure Δ) (i : I) : Measure Δ :=
  ((π.weight i:ℝ≥0∞)⁻¹) • sLaw.withDensity (posteriorCoordWeight i)

theorem posteriorCanonicalRows_probability (π : FullFiniteDecisionPrior I) (sLaw : Measure Δ) (hπ : PosteriorHasPrior π sLaw) (i : I) :
    IsProbabilityMeasure (posteriorCanonicalRows π sLaw i) := by
  constructor
  rw [posteriorCanonicalRows,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,hπ i]
  exact ENNReal.inv_mul_cancel
    (by exact_mod_cast (ne_of_gt (π.positive i))) ENNReal.coe_ne_top

theorem posteriorCanonicalRows_weighted (π : FullFiniteDecisionPrior I) (sLaw : Measure Δ) (i : I) :
    (π.weight i : ℝ≥0∞) • posteriorCanonicalRows π sLaw i=sLaw.withDensity (posteriorCoordWeight i) := by
  rw [posteriorCanonicalRows,smul_smul,mul_comm,ENNReal.inv_mul_cancel
    (by exact_mod_cast (ne_of_gt (π.positive i))) ENNReal.coe_ne_top,one_smul]

theorem posteriorCanonicalRows_reference (π : FullFiniteDecisionPrior I) (sLaw : Measure Δ) (hπ : PosteriorHasPrior π sLaw) :
    letI := posteriorCanonicalRows_probability π sLaw hπ
    posteriorReference π (posteriorCanonicalRows π sLaw)=sLaw := by
  letI := posteriorCanonicalRows_probability π sLaw hπ
  unfold posteriorReference
  simp_rw [posteriorCanonicalRows_weighted]
  exact posterior_add_weighted_rows sLaw

theorem posteriorCanonicalRows_has_exact_law (π : FullFiniteDecisionPrior I) (sLaw : Measure Δ)
    [IsProbabilityMeasure sLaw] (hπ : PosteriorHasPrior π sLaw) :
    letI := posteriorCanonicalRows_probability π sLaw hπ
    finitePosteriorLaw π (posteriorCanonicalRows π sLaw)=sLaw := by
  letI := posteriorCanonicalRows_probability π sLaw hπ
  let P := posteriorCanonicalRows π sLaw
  letI (i : I) : IsProbabilityMeasure (P i) := posteriorCanonicalRows_probability π sLaw hπ i
  have hre : posteriorReference π P=sLaw := posteriorCanonicalRows_reference π sLaw hπ
  have hAE (i : I) : (fun x=>ENNReal.ofReal ((finitePosteriorReadout π P x).val i))
      =ᵐ[sLaw] posteriorCoordWeight i := by
    let v := fun x=>ENNReal.ofReal ((finitePosteriorReadout π P x).val i)
    let f := posteriorCoordWeight i
    have hv : Measurable v := (posteriorCoordWeight_measurable i).comp
      (finitePosteriorReadout_measurable π P)
    have hEq := finitePosteriorReadout_weighted_density π P i
    rw [hre,posteriorCanonicalRows_weighted π sLaw i] at hEq
    have e : sLaw.withDensity v=sLaw.withDensity f := hEq
    have h1 := Measure.rnDeriv_withDensity sLaw hv
    rw [e] at h1
    exact h1.symm.trans (Measure.rnDeriv_withDensity sLaw (posteriorCoordWeight_measurable i))
  have hAll := ae_all_iff.mpr hAE
  have hId : finitePosteriorReadout π P =ᵐ[sLaw] id := by
    filter_upwards [hAll] with x h
    apply Subtype.ext
    funext i
    exact (ENNReal.ofReal_eq_ofReal_iff
      ((finitePosteriorReadout π P x).property.1 i) (x.property.1 i)).mp (h i)
  rw [finitePosteriorLaw,hre,Measure.map_congr hId,Measure.map_id]

#print axioms posteriorCanonicalRows_has_exact_law
end PosteriorCanonicalLaw
section PosteriorMartingale
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Δ" => FinitePosteriorSimplex I

theorem bind_finset_sum_actual {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (k : Kernel A B) (F : Finset C) (p : C→Measure A) :
    k ∘ₘ (∑ i∈F,p i) = ∑ i∈F,(k ∘ₘ p i) := by
  ext1 E hE
  simp only [Measure.bind_apply hE k.aemeasurable,Measure.finsetSum_apply,lintegral_finsetSum_measure]

theorem tilt_fst_swap_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (a : Measure A) [IsFiniteMeasure a] (k : Kernel A B) [IsMarkovKernel k]
    (g : A→ℝ≥0∞) (hg : Measurable g) :
    (((a ⊗ₘ k).map Prod.swap).withDensity (fun z=>g z.2)).fst = k ∘ₘ a.withDensity g := by
  ext1 E hE
  rw [Measure.fst_apply hE,withDensity_apply _ (measurable_fst hE)]
  have hgm : Measurable (fun p : B×A=>g p.2) := hg.comp measurable_snd
  have e₁ : Prod.swap ⁻¹' (Prod.fst ⁻¹' E) = (univ : Set A) ×ˢ E := by
    ext x
    simp [Prod.swap]
  rw [setLIntegral_map (μ := a ⊗ₘ k) (measurable_fst hE) hgm measurable_swap,e₁,
    Measure.bind_apply hE k.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul a hg (Kernel.measurable_coe k hE)]
  have hgm' : Measurable (fun p : A×B=>g p.1) := hg.comp measurable_fst
  rw [show (fun p : A×B=> g (Prod.swap p).2)=(fun p=>g p.1) from rfl,
    Measure.setLIntegral_compProd hgm' MeasurableSet.univ hE]
  simp only [Measure.restrict_univ,lintegral_const,Measure.restrict_apply_univ,Pi.mul_apply]

/-- Coordinate martingale identity, as equality of measures on all
coarse-observation events. The laws are ordered coarse, then fine. -/
def IsPosteriorMartingale (a b : Measure Δ) (m : Measure (Δ×Δ)) : Prop :=
  m.fst=a ∧ m.snd=b ∧
    ∀ i,(m.withDensity (fun z=>posteriorCoordWeight i z.2)).fst =
      a.withDensity (posteriorCoordWeight i)

theorem posterior_conditional_moment_explicit
    {a b : Measure Δ} {m : Measure (Δ×Δ)}
    (h : IsPosteriorMartingale a b m) (i : I) (E : Set Δ) (hE : MeasurableSet E) :
    (∫⁻ z in Prod.fst ⁻¹' E,posteriorCoordWeight i z.2 ∂m) =
      ∫⁻ x in E,posteriorCoordWeight i x ∂a := by
  have hh := congrArg (fun r : Measure Δ=>r E) (h.2.2 i)
  rwa [Measure.fst_apply hE,withDensity_apply _ (measurable_fst hE),withDensity_apply _ hE] at hh

theorem posteriorWeightedKernel_iff_martingale
    (π : FullFiniteDecisionPrior I) (a b : Measure Δ)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] :
    (∃ k : Kernel Δ Δ, IsMarkovKernel k ∧
      ∀ i,k ∘ₘ posteriorCanonicalRows π b i=posteriorCanonicalRows π a i) ↔
    ∃ m : Measure (Δ×Δ),IsFiniteMeasure m ∧ IsPosteriorMartingale a b m := by
  constructor
  · rintro ⟨k,hk,h⟩
    have hw (i : I) : k ∘ₘ b.withDensity (posteriorCoordWeight i)=a.withDensity (posteriorCoordWeight i) := by
      rw [← posteriorCanonicalRows_weighted π b i,Measure.bind_smul _ _ k.aemeasurable,
        h i,posteriorCanonicalRows_weighted π a i]
    have hFull : k ∘ₘ b=a := by
      nth_rewrite 1 [← posterior_add_weighted_rows b]
      rw [bind_finset_sum_actual]
      simp_rw [hw]
      exact posterior_add_weighted_rows a
    let m : Measure (Δ×Δ) := (b ⊗ₘ k).map Prod.swap
    refine ⟨m,Measure.isFiniteMeasure_map _ _,⟨?_,?_,?_⟩⟩
    · rw [show m=(b ⊗ₘ k).map Prod.swap from rfl,Measure.fst_map_swap,
        Measure.snd_compProd,hFull]
    · rw [show m=(b ⊗ₘ k).map Prod.swap from rfl,Measure.snd_map_swap,Measure.fst_compProd]
    · intro i
      exact (tilt_fst_swap_compProd b k _ (posteriorCoordWeight_measurable i)).trans (hw i)
  · rintro ⟨m,hm,h⟩
    haveI : Nonempty Δ := by
      by_contra h0
      haveI : IsEmpty Δ := not_nonempty_iff.mp h0
      have H : a univ=1 := measure_univ
      rw [show (univ : Set Δ)=∅ from Subsingleton.elim _ _,measure_empty] at H
      exact zero_ne_one H
    let ρ := m.map Prod.swap
    letI : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map m _
    let k := ρ.condKernel
    haveI : IsMarkovKernel k := inferInstanceAs (IsMarkovKernel ρ.condKernel)
    have hρ : ρ.fst=b := by dsimp [ρ]; rw [Measure.fst_map_swap,h.2.1]
    have hd := ρ.disintegrate k
    rw [hρ] at hd
    have he : (b ⊗ₘ k).map Prod.swap=m := by
      rw [hd,show ρ=m.map Prod.swap from rfl,Measure.map_map measurable_swap measurable_swap]
      exact Measure.map_id
    refine ⟨k,inferInstance,fun i=>?_⟩
    have hw := (tilt_fst_swap_compProd b k _ (posteriorCoordWeight_measurable i)).symm
    rw [he,h.2.2 i] at hw
    rw [posteriorCanonicalRows,Measure.bind_smul _ _ k.aemeasurable,hw]
    rfl

#print axioms posterior_conditional_moment_explicit
#print axioms posteriorWeightedKernel_iff_martingale
end PosteriorMartingale
section ArbitraryPosteriorComparison
universe u v w
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
variable {X : Type v} {Y : Type w} [MeasurableSpace X] [MeasurableSpace Y]
variable [StandardBorelSpace X] [StandardBorelSpace Y]
variable (π : FullFiniteDecisionPrior I) (P : I→Measure X) (Q : I→Measure Y)
  [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]

theorem posteriorCanonicalRows_report (i : I) :
    posteriorCanonicalRows π (finitePosteriorLaw π P) i =
      (P i).map (finitePosteriorReadout π P) := by
  rw [posteriorCanonicalRows,finitePosteriorLaw_weighted,smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast (ne_of_gt (π.positive i))) ENNReal.coe_ne_top,one_smul]

/-- The printed equivalence between a genuine garbling of the original
observations and a martingale coupling of the genuine posterior laws. -/
theorem original_garbling_iff_posterior_martingale :
    (∃ k : Kernel Y X, IsMarkovKernel k ∧ ∀ i,k ∘ₘ Q i=P i) ↔
    ∃ m : Measure (FinitePosteriorSimplex I × FinitePosteriorSimplex I),
      IsFiniteMeasure m ∧ IsPosteriorMartingale (finitePosteriorLaw π P) (finitePosteriorLaw π Q) m := by
  let rp := Kernel.deterministic (finitePosteriorReadout π P) (finitePosteriorReadout_measurable π P)
  let rq := Kernel.deterministic (finitePosteriorReadout π Q) (finitePosteriorReadout_measurable π Q)
  letI : IsMarkovKernel rp := Kernel.isMarkovKernel_deterministic (finitePosteriorReadout_measurable π P)
  letI : IsMarkovKernel rq := Kernel.isMarkovKernel_deterministic (finitePosteriorReadout_measurable π Q)
  obtain ⟨sp,hsp,hsp'⟩ := finitePosterior_experiment_reverse π P
  obtain ⟨sq,hsq,hsq'⟩ := finitePosterior_experiment_reverse π Q
  have hp (i : I) : rp ∘ₘ P i=posteriorCanonicalRows π (finitePosteriorLaw π P) i :=
    (posteriorReadout_reports_state π P i).trans (posteriorCanonicalRows_report π P i).symm
  have hq (i : I) : rq ∘ₘ Q i=posteriorCanonicalRows π (finitePosteriorLaw π Q) i :=
    (posteriorReadout_reports_state π Q i).trans (posteriorCanonicalRows_report π Q i).symm
  have hp' (i : I) : sp ∘ₘ posteriorCanonicalRows π (finitePosteriorLaw π P) i=P i := by
    rw [posteriorCanonicalRows_report π P i,hsp' i]
  have hq' (i : I) : sq ∘ₘ posteriorCanonicalRows π (finitePosteriorLaw π Q) i=Q i := by
    rw [posteriorCanonicalRows_report π Q i,hsq' i]
  rw [← posteriorWeightedKernel_iff_martingale π]
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨rp ∘ₖ (k ∘ₖ sq),inferInstance,fun i=>?_⟩
    rw [← Measure.comp_assoc,← Measure.comp_assoc,hq' i,h i,hp i]
  · rintro ⟨k,hk,h⟩
    refine ⟨sp ∘ₖ (k ∘ₖ rq),inferInstance,fun i=>?_⟩
    rw [← Measure.comp_assoc,← Measure.comp_assoc,hq i,h i,hp' i]

#print axioms original_garbling_iff_posterior_martingale
end ArbitraryPosteriorComparison

section CompactLinearCells

variable {I J : Type*} [Fintype I] [DecidableEq I] [Finite J]
variable (a : J→((I→ℝ) →L[ℝ] ℝ)) (b : J→ℝ)

/-- Actual closed finite system of affine inequalities in the full
posterior-coordinate space. Equalities are represented by two tests. -/
def finiteLinearCell : Set (I→ℝ) := {x | ∀ j,a j x ≤ b j}

def linearTightPattern (x : I→ℝ) : Set J := {j | a j x=b j}

theorem finiteLinearCell_closed : IsClosed (finiteLinearCell a b) := by
  have e : finiteLinearCell a b=⋂ j, (fun x : I→ℝ=>a j x) ⁻¹' Iic (b j) := by
    ext x
    simp [finiteLinearCell]
  rw [e]
  exact isClosed_iInter fun j=>isClosed_Iic.preimage (a j).continuous

theorem finiteLinearCell_convex : Convex ℝ (finiteLinearCell a b) := by
  intro x hx y hy p q hp hq hpq j
  change a j (p • x+q • y)≤b j
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    p*a j x+q*a j y ≤ p*b j+q*b j :=
      add_le_add (mul_le_mul_of_nonneg_left (hx j) hp)
        (mul_le_mul_of_nonneg_left (hy j) hq)
    _ = b j := by rw [← add_mul,hpq,one_mul]

theorem linearTightPattern_vertex_determines {x y : I→ℝ}
    (hx : x∈(finiteLinearCell a b).extremePoints ℝ)
    (hy : linearTightPattern a b x ⊆ linearTightPattern a b y) : x=y := by
  let K := finiteLinearCell a b
  let p (t : ℝ) : I→ℝ := x+t • (x-y)
  let q (t : ℝ) : I→ℝ := x-t • (x-y)
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, a j (p t)≤b j ∧ a j (q t)≤b j := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : a j x=b j
    · have hk : a j y=b j := hy h
      apply Filter.Eventually.of_forall
      intro t
      simp [p,q,map_smul,smul_eq_mul,h,hk]
    · have hxj : a j x<b j := lt_of_le_of_ne (hx.1 j) h
      have cp : Continuous (fun t => a j (p t)) := by
        unfold p
        exact (a j).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have cq : Continuous (fun t => a j (q t)) := by
        unfold q
        exact (a j).continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))
      have hp' : {t : ℝ | a j (p t)<b j}∈𝓝 0 :=
        (isOpen_Iio.preimage cp).mem_nhds (by simpa [p] using hxj)
      have hq' : {t : ℝ | a j (q t)<b j}∈𝓝 0 :=
        (isOpen_Iio.preimage cq).mem_nhds (by simpa [q] using hxj)
      filter_upwards [hp',hq'] with t ht ht'
      exact ⟨ht.le,ht'.le⟩
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioi (0:ℝ) :=
    self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and hr).exists
  have hpK : p t∈K := fun j=>(ht j).1
  have hqK : q t∈K := fun j=>(ht j).2
  have hseg : x∈openSegment ℝ (p t) (q t) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    change (1/2:ℝ)*(x i+t*(x i-y i))+(1/2:ℝ)*(x i-t*(x i-y i))=x i
    ring
  have hEq : p t=x := (mem_extremePoints_iff_left.mp hx).2 _ hpK _ hqK hseg
  funext i
  have hi := congrFun hEq i
  change x i+t*(x i-y i)=x i at hi
  have hh : t*(x i-y i)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt hs))

theorem finiteLinearCell_vertices_finite : Set.Finite ((finiteLinearCell a b).extremePoints ℝ) := by
  let T := ((finiteLinearCell a b).extremePoints ℝ)
  have hinj : Injective (fun x : T => linearTightPattern a b x.val) := by
    intro x y h
    exact Subtype.ext (linearTightPattern_vertex_determines a b x.property h.le)
  haveI : Finite T := Finite.of_injective _ hinj
  exact Set.toFinite _

theorem compactLinearCell_eq_convexHull_vertices (hc : IsCompact (finiteLinearCell a b)) :
    convexHull ℝ ((finiteLinearCell a b).extremePoints ℝ)=finiteLinearCell a b := by
  have hF := finiteLinearCell_vertices_finite a b
  have h := closure_convexHull_extremePoints hc (finiteLinearCell_convex a b)
  rwa [hF.isClosed_convexHull ℝ |>.closure_eq] at h

#print axioms linearTightPattern_vertex_determines
#print axioms finiteLinearCell_vertices_finite
#print axioms compactLinearCell_eq_convexHull_vertices
end CompactLinearCells
section LiteralDecisionMenuCells
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A nonempty finite menu. Zero main actions are excluded; different
menus may use genuinely different finite action sets. -/
structure FinitePosteriorMenu (I : Type*) where
  extraActions : ℕ
  payoff : Fin (extraActions+1) → (I→ℝ)

def posteriorDot (u : I→ℝ) : (I→ℝ) →L[ℝ] ℝ :=
  ∑ i, u i • (ContinuousLinearMap.proj i)

theorem posteriorDot_apply (u x : I→ℝ) :
    posteriorDot u x = ∑ i,u i*x i := by
  simp [posteriorDot]

theorem posteriorDot_sub (u v : I→ℝ) (x : I→ℝ) :
    posteriorDot (fun i=>u i-v i) x=posteriorDot u x-posteriorDot v x := by
  simp only [posteriorDot_apply,sub_mul,Finset.sum_sub_distrib]

abbrev MenuAction (m : FinitePosteriorMenu I) := Fin (m.extraActions+1)

variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I)
local notation "Δ" => FinitePosteriorSimplex I

def posteriorActionOptimal (x : I→ℝ) (j : Fin k) (u : MenuAction (panel j)) : Prop :=
  ∀ v : MenuAction (panel j),posteriorDot ((panel j).payoff v) x≤posteriorDot ((panel j).payoff u) x

theorem posteriorActionOptimal_exists (x : I→ℝ) (j : Fin k) :
    ∃ u : MenuAction (panel j),posteriorActionOptimal panel x j u := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun u : MenuAction (panel j) => posteriorDot ((panel j).payoff u) x) Finset.univ_nonempty
  exact ⟨u,fun v=>hu v (Finset.mem_univ v)⟩

theorem posteriorActionOptimal_closed (j : Fin k) (u : MenuAction (panel j)) :
    IsClosed {x : I→ℝ | posteriorActionOptimal panel x j u} := by
  rw [show {x : I→ℝ | posteriorActionOptimal panel x j u} =
    ⋂ v : MenuAction (panel j),{x : I→ℝ | posteriorDot ((panel j).payoff v) x ≤
      posteriorDot ((panel j).payoff u) x} from by ext x; simp [posteriorActionOptimal]]
  exact isClosed_iInter (fun v=>isClosed_le (posteriorDot _).continuous (posteriorDot _).continuous)

/-- Exact printed C(x) in ambient coordinate space. Zero coordinates
are respected even when no listed decision action exposes that face. -/
def preservingMenuCell (x : Δ) : Set (I→ℝ) :=
  {y | y∈finitePosteriorSet I ∧
       (∀ i,x.val i=0 → y i=0) ∧
       (∀ j u,posteriorActionOptimal panel x.val j u→posteriorActionOptimal panel y j u)}

theorem self_mem_preservingMenuCell (x : Δ) : x.val∈preservingMenuCell panel x :=
  ⟨x.property,fun _ h=>h,fun _ _ h=>h⟩

@[expose] def MenuCellTests (panel : Fin k→FinitePosteriorMenu I) : Type u :=
  (I ⊕ Bool) ⊕ (I ⊕ (Σ j : Fin k, MenuAction (panel j) × MenuAction (panel j)))

instance : Finite (MenuCellTests panel) := by
  unfold MenuCellTests
  infer_instance

def MENUCellRow (x : Δ) : MenuCellTests panel → ((I→ℝ) →L[ℝ] ℝ) := by
  classical
  exact fun z => match z with
    | .inl (.inl i) => -(ContinuousLinearMap.proj i)
    | .inl (.inr false) => posteriorDot (fun _ => 1)
    | .inl (.inr true) => -posteriorDot (fun _ => 1)
    | .inr (.inl i) => if x.val i=0 then ContinuousLinearMap.proj i else 0
    | .inr (.inr ⟨j,u,v⟩) => if posteriorActionOptimal panel x.val j u
        then posteriorDot (fun i=>(panel j).payoff v i-(panel j).payoff u i) else 0

def MENUCellBound : MenuCellTests panel → ℝ
  | .inl (.inr false) => 1
  | .inl (.inr true) => -1
  | _ => 0

theorem preservingMenuCell_as_finite (x : Δ) :
    preservingMenuCell panel x = finiteLinearCell (MENUCellRow panel x) (MENUCellBound panel) := by
  classical
  ext y
  change (y∈finitePosteriorSet I ∧ _ ∧ _) ↔ ∀ z, MENUCellRow panel x z y≤MENUCellBound panel z
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h₂,h₃⟩ ((i|(false|true))|(i|⟨j,u,v⟩))
    · simpa [MENUCellRow,MENUCellBound] using h₀ i
    · simp [MENUCellRow,MENUCellBound,posteriorDot_apply,h₁]
    · simp [MENUCellRow,MENUCellBound,posteriorDot_apply,h₁]
    · by_cases h : x.val i=0
      · simpa [MENUCellRow,MENUCellBound,h] using (h₂ i h).le
      · simp [MENUCellRow,MENUCellBound,h]
    · by_cases h : posteriorActionOptimal panel x.val j u
      · simpa [MENUCellRow,MENUCellBound,h,posteriorDot_sub,sub_nonpos] using h₃ j u h v
      · simp [MENUCellRow,MENUCellBound,h]
  · intro h
    have h₀ (i : I) : 0≤y i := by
      simpa [MENUCellRow,MENUCellBound] using h (.inl (.inl i))
    have h₁ : ∑ i,y i=1 := by
      have hU : ∑ i,y i≤1 := by
        simpa [MENUCellRow,MENUCellBound,posteriorDot_apply] using h (.inl (.inr false))
      have hL : -(∑ i,y i)≤ -1 := by
        simpa [MENUCellRow,MENUCellBound,posteriorDot_apply] using h (.inl (.inr true))
      linarith
    refine ⟨⟨h₀,h₁⟩,fun i hxi=>le_antisymm ?_ (h₀ i),fun j u hu v=>?_⟩
    · simpa [MENUCellRow,MENUCellBound,hxi] using h (.inr (.inl i))
    · simpa [MENUCellRow,MENUCellBound,hu,posteriorDot_sub,sub_nonpos] using h (.inr (.inr ⟨j,u,v⟩))

theorem finitePosteriorSet_compact : IsCompact (finitePosteriorSet I) := by
  apply (isCompact_univ_pi (fun _ : I=>isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
  · rw [show finitePosteriorSet I = (⋂ i : I,{x : I→ℝ | 0≤x i}) ∩
      {x : I→ℝ | (∑ i,x i)=1} from by ext x; simp [finitePosteriorSet]]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _=>continuous_apply i)) continuous_const)
  · intro x hx
    refine mem_univ_pi.mpr fun i=>⟨hx.1 i,?_⟩
    rw [← hx.2]
    exact Finset.single_le_sum (fun j _=>hx.1 j) (Finset.mem_univ i)

theorem preservingMenuCell_compact (x : Δ) : IsCompact (preservingMenuCell panel x) := by
  refine (finitePosteriorSet_compact (I := I)).of_isClosed_subset ?_ (fun _ h=>h.1)
  rw [preservingMenuCell_as_finite]
  exact finiteLinearCell_closed _ _

theorem preservingMenuCell_convex (x : Δ) : Convex ℝ (preservingMenuCell panel x) := by
  rw [preservingMenuCell_as_finite]
  exact finiteLinearCell_convex _ _

theorem preservingMenuCell_vertices_finite (x : Δ) :
    ((preservingMenuCell panel x).extremePoints ℝ).Finite := by
  rw [preservingMenuCell_as_finite]
  exact finiteLinearCell_vertices_finite _ _

theorem preservingMenuCell_convexHull_vertices (x : Δ) :
    convexHull ℝ ((preservingMenuCell panel x).extremePoints ℝ)=preservingMenuCell panel x := by
  have hc := preservingMenuCell_compact panel x
  rw [preservingMenuCell_as_finite] at hc ⊢
  exact compactLinearCell_eq_convexHull_vertices _ _ hc

theorem preservingMenuCell_nested (x y : Δ) (hy : y.val∈preservingMenuCell panel x) :
    preservingMenuCell panel y ⊆ preservingMenuCell panel x := by
  intro z hz
  exact ⟨hz.1,fun i hi=>hz.2.1 i (hy.2.1 i hi),fun j u hu=>hz.2.2 j u (hy.2.2 j u hu)⟩

#print axioms preservingMenuCell_as_finite
#print axioms preservingMenuCell_convexHull_vertices
#print axioms preservingMenuCell_nested

abbrev MenuActivePattern := (Set I) × Set (Σ j : Fin k, MenuAction (panel j))

def concreteMenuActivePattern (x : Δ) : MenuActivePattern panel :=
  ({i | x.val i=0},{r | posteriorActionOptimal panel x.val r.1 r.2})

def menuCellOfPattern (s : MenuActivePattern panel) : Set (I→ℝ) :=
  {y | y∈finitePosteriorSet I ∧
       (∀ i,i∈s.1→y i=0) ∧
       (∀ r ∈ s.2,posteriorActionOptimal panel y r.1 r.2)}

theorem preservingMenuCell_factor (x : Δ) :
    preservingMenuCell panel x=menuCellOfPattern panel (concreteMenuActivePattern panel x) := by
  ext y
  simp [preservingMenuCell,menuCellOfPattern,concreteMenuActivePattern,Sigma.forall]

theorem preservingMenuCell_finite_range :
    (range (preservingMenuCell panel)).Finite := by
  have h : (range (menuCellOfPattern panel)).Finite := Set.finite_range _
  refine h.subset ?_
  rintro F ⟨x,rfl⟩
  exact ⟨concreteMenuActivePattern panel x,(preservingMenuCell_factor panel x).symm⟩

theorem posteriorCellGraph_measurable :
    MeasurableSet {z : Δ×Δ | z.2.val∈preservingMenuCell panel z.1} := by
  let S (i : I) := {z : Δ×Δ | z.1.val i=0}
  let T (i : I) := {z : Δ×Δ | z.2.val i=0}
  let U (j : Fin k) (a : MenuAction (panel j)) :=
    {z : Δ×Δ | posteriorActionOptimal panel z.1.val j a}
  let V (j : Fin k) (a : MenuAction (panel j)) :=
    {z : Δ×Δ | posteriorActionOptimal panel z.2.val j a}
  have hS (i : I) : MeasurableSet (S i) :=
    measurableSet_eq_fun
      (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_fst) measurable_const
  have hT (i : I) : MeasurableSet (T i) :=
    measurableSet_eq_fun
      (((measurable_pi_apply i).comp measurable_subtype_coe).comp measurable_snd) measurable_const
  have hU (j : Fin k) (a : MenuAction (panel j)) : MeasurableSet (U j a) :=
    (measurable_subtype_coe.comp measurable_fst) (posteriorActionOptimal_closed panel j a).measurableSet
  have hV (j : Fin k) (a : MenuAction (panel j)) : MeasurableSet (V j a) :=
    (measurable_subtype_coe.comp measurable_snd) (posteriorActionOptimal_closed panel j a).measurableSet
  have he : {z : Δ×Δ | z.2.val∈preservingMenuCell panel z.1} =
      (⋂ i,(S i)ᶜ∪T i) ∩ (⋂ j,⋂ a,(U j a)ᶜ∪V j a) := by
    ext z
    simp [preservingMenuCell,S,T,U,V,imp_iff_not_or]
  rw [he]
  exact (MeasurableSet.iInter (fun i=>(hS i).compl.union (hT i))).inter
    (MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun a=>(hU j a).compl.union (hV j a))))

theorem linear_positive_left_zero {p q s t : ℝ} (hp : 0<p) (hq : 0<q)
    (hs : 0≤s) (ht : 0≤t) (he : p*s+q*t=0) : s=0 := by
  have h := add_eq_zero_iff_of_nonneg (mul_nonneg hp.le hs) (mul_nonneg hq.le ht)
  exact (mul_eq_zero.mp ((h.mp he).1)).resolve_left hp.ne'

theorem preservingMenuCell_isFace (x y : Δ) (hy : y.val∈preservingMenuCell panel x) :
    IsExtreme ℝ (preservingMenuCell panel x) (preservingMenuCell panel y) := by
  refine ⟨preservingMenuCell_nested panel x y hy,?_⟩
  intro u hu v hv z hz hzseg
  obtain ⟨p,q,hp,hq,hpq,rfl⟩ := hzseg
  refine ⟨hu.1,fun i hi=>?_ ,fun j a ha b=>?_⟩
  · have h := hz.2.1 i hi
    change p*u i+q*v i=0 at h
    exact linear_positive_left_zero hp hq (hu.1.1 i) (hv.1.1 i) h
  · obtain ⟨c,hc⟩ := posteriorActionOptimal_exists panel x.val j
    let L := fun d : MenuAction (panel j) => posteriorDot ((panel j).payoff d)
    have hcu := hu.2.2 j c hc a
    have hcv := hv.2.2 j c hc a
    have hcz := hz.2.2 j a ha c
    change L a u≤L c u at hcu
    change L a v≤L c v at hcv
    change L c (p • u+q • v)≤L a (p • u+q • v) at hcz
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hcz
    have hEq : p*(L c u-L a u)+q*(L c v-L a v)=0 := by
      apply le_antisymm
      · linarith
      · exact add_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hcu))
          (mul_nonneg hq.le (sub_nonneg.mpr hcv))
    have hzU := sub_eq_zero.mp (linear_positive_left_zero hp hq (sub_nonneg.mpr hcu) (sub_nonneg.mpr hcv) hEq)
    exact (hu.2.2 j c hc b).trans_eq hzU

theorem preservingMenuCell_vertices_global_finite :
    (⋃ x : Δ,(preservingMenuCell panel x).extremePoints ℝ).Finite := by
  let T := range (preservingMenuCell panel)
  have hT : T.Finite := preservingMenuCell_finite_range panel
  letI : Finite T := hT.to_subtype
  have hfin : (⋃ s : T,s.val.extremePoints ℝ).Finite := Set.finite_iUnion (fun s=>by
    obtain ⟨x,hx⟩ := s.property
    rw [← hx]
    exact preservingMenuCell_vertices_finite panel x)
  refine hfin.subset ?_
  rintro t ht
  obtain ⟨x,hx⟩ := mem_iUnion.mp ht
  exact mem_iUnion.mpr ⟨⟨preservingMenuCell panel x,mem_range_self x⟩,hx⟩

#print axioms preservingMenuCell_finite_range
#print axioms posteriorCellGraph_measurable
#print axioms preservingMenuCell_isFace
#print axioms preservingMenuCell_vertices_global_finite

theorem preservingMenuCell_vertex_own_singleton (x : Δ)
    (hx : x.val∈(preservingMenuCell panel x).extremePoints ℝ) :
    preservingMenuCell panel x={x.val} := by
  apply Subset.antisymm
  · intro y hy
    rw [mem_singleton_iff]
    have hC := preservingMenuCell_as_finite panel x
    have hx' := hC ▸ hx
    symm
    apply linearTightPattern_vertex_determines _ _ hx'
    rintro ((i|(false|true))|(i|⟨j,u,v⟩)) hh
    all_goals
      change MENUCellRow panel x _ x.val=MENUCellBound panel _ at hh
      change MENUCellRow panel x _ y=MENUCellBound panel _
    · change -(x.val i)=0 at hh
      simp only [neg_eq_zero] at hh
      change -(y i)=0
      rw [hy.2.1 i hh,neg_zero]
    · simp [MENUCellBound,MENUCellRow,posteriorDot_apply,hy.1.2]
    · simp [MENUCellBound,MENUCellRow,posteriorDot_apply,hy.1.2]
    · by_cases h : x.val i=0
      · simp [MENUCellBound,MENUCellRow,h,hy.2.1 i h]
      · simp [MENUCellBound,MENUCellRow,h]
    · by_cases hu : posteriorActionOptimal panel x.val j u
      · have he : posteriorDot ((panel j).payoff v) x.val=
          posteriorDot ((panel j).payoff u) x.val := by
          simpa [MENUCellBound,MENUCellRow,hu,posteriorDot_sub,sub_eq_zero] using hh
        have hv : posteriorActionOptimal panel x.val j v :=
          fun w => (hu w).trans_eq he.symm
        have he' := le_antisymm (hy.2.2 j u hu v) (hy.2.2 j v hv u)
        simp [MENUCellBound,MENUCellRow,hu,posteriorDot_sub,he']
      · simp [MENUCellBound,MENUCellRow,hu]
  · intro y hy
    rw [mem_singleton_iff.mp hy]
    exact self_mem_preservingMenuCell panel x

theorem preservingMenuCell_vertex_iff_singleton (x y : Δ) (hy : y.val∈preservingMenuCell panel x) :
    y.val∈(preservingMenuCell panel x).extremePoints ℝ ↔ preservingMenuCell panel y={y.val} := by
  constructor
  · intro h
    apply preservingMenuCell_vertex_own_singleton panel y
    refine ⟨self_mem_preservingMenuCell panel y,?_⟩
    intro l hl r hr hp
    exact h.2 (preservingMenuCell_nested panel x y hy hl) (preservingMenuCell_nested panel x y hy hr) hp
  · intro h
    apply (preservingMenuCell_isFace panel x y hy).extremePoints_subset_extremePoints
    exact (isExtreme_singleton (𝕜 := ℝ)).mp (h.symm ▸ IsExtreme.refl ℝ ({y.val} : Set (I→ℝ)))

#print axioms preservingMenuCell_vertex_iff_singleton
end LiteralDecisionMenuCells
section FiniteBarycentricCandidates
open scoped Classical
variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]

/-- Finite simplex of weights, with zero coordinates and a prescribed
barycenter in the original coordinate space. -/
def finiteBarycenterMap (v : J→I→ℝ) : (J→ℝ) →L[ℝ] (I→ℝ) :=
  ContinuousLinearMap.pi fun i=>posteriorDot (fun j=>v j i)

theorem finiteBarycenterMap_apply (v : J→I→ℝ) (w : J→ℝ) (i : I) :
    finiteBarycenterMap v w i=∑ j,w j*v j i := by
  simp [finiteBarycenterMap,posteriorDot_apply,mul_comm]

def finiteBarycentricFeasible (v : J→I→ℝ) (allowed : Set J) (x : I→ℝ) : Set (J→ℝ) :=
  {w | w∈finitePosteriorSet J ∧ (∀ j∉allowed,w j=0) ∧ finiteBarycenterMap v w=x}

abbrev FiniteBarycentricRows (I J : Type*) := (J ⊕ J) ⊕ (Bool ⊕ (I×Bool))

def finiteBaryRow (v : J→I→ℝ) (S : Set J) :
    FiniteBarycentricRows I J → ((J→ℝ) →L[ℝ] ℝ) := by
  classical
  exact fun z=>match z with
    | .inl (.inl j) => -(ContinuousLinearMap.proj j)
    | .inl (.inr j) => if j∈S then 0 else ContinuousLinearMap.proj j
    | .inr (.inl false) => posteriorDot (fun _=>1)
    | .inr (.inl true) => -posteriorDot (fun _=>1)
    | .inr (.inr (i,false)) => posteriorDot (fun j=>v j i)
    | .inr (.inr (i,true)) => -posteriorDot (fun j=>v j i)

def finiteBaryBounds (x : I→ℝ) : FiniteBarycentricRows I J→ℝ
  | .inl _ => 0
  | .inr (.inl false) => 1
  | .inr (.inl true) => -1
  | .inr (.inr (i,false)) => x i
  | .inr (.inr (i,true)) => -x i

theorem finiteBarycentricFeasible_as_cells (v : J→I→ℝ) (S : Set J) (x : I→ℝ) :
    finiteBarycentricFeasible v S x=finiteLinearCell (finiteBaryRow v S) (finiteBaryBounds x) := by
  classical
  ext w
  change (w∈finitePosteriorSet J ∧ (∀ j∉S,w j=0) ∧ finiteBarycenterMap v w=x) ↔
    ∀ z,finiteBaryRow v S z w ≤ finiteBaryBounds x z
  constructor
  · rintro ⟨⟨hp,hs⟩,hz,hEq⟩ ((j|j)|((false|true)|⟨i,(false|true)⟩))
    · simpa [finiteBaryRow,finiteBaryBounds] using hp j
    · by_cases h : j∈S
      · simp [finiteBaryRow,finiteBaryBounds,h]
      · simp [finiteBaryRow,finiteBaryBounds,h,hz j h]
    · simp [finiteBaryRow,finiteBaryBounds,posteriorDot_apply,hs]
    · simp [finiteBaryRow,finiteBaryBounds,posteriorDot_apply,hs]
    · exact (congrFun hEq i).le
    · exact (congrArg Neg.neg (congrFun hEq i)).le
  · intro h
    have h0 (j : J) : 0≤w j := by simpa [finiteBaryRow,finiteBaryBounds] using h (.inl (.inl j))
    refine ⟨⟨h0,?_⟩,fun j hj=>le_antisymm ?_ (h0 j),funext (fun i=>?_ )⟩
    · have hU : ∑ j,w j≤1 := by
        simpa [finiteBaryRow,finiteBaryBounds,posteriorDot_apply] using h (.inr (.inl false))
      have hL : -(∑ j,w j)≤ -1 := by
        simpa [finiteBaryRow,finiteBaryBounds,posteriorDot_apply] using h (.inr (.inl true))
      linarith
    · simpa [finiteBaryRow,finiteBaryBounds,hj] using h (.inl (.inr j))
    · exact le_antisymm (h (.inr (.inr ⟨i,false⟩))) (neg_le_neg_iff.mp (h (.inr (.inr ⟨i,true⟩))))

theorem finiteBarycentricFeasible_compact (v : J→I→ℝ) (S : Set J) (x : I→ℝ) :
    IsCompact (finiteBarycentricFeasible v S x) := by
  refine (finitePosteriorSet_compact (I := J)).of_isClosed_subset ?_ (fun _ h=>h.1)
  rw [finiteBarycentricFeasible_as_cells]
  exact finiteLinearCell_closed _ _

theorem finiteBarycentricFeasible_argmax_vertex
    (v : J→I→ℝ) (S : Set J) (x : I→ℝ) (h : (finiteBarycentricFeasible v S x).Nonempty)
    (score : (J→ℝ) →L[ℝ] ℝ) :
    ∃ w∈(finiteBarycentricFeasible v S x).extremePoints ℝ,
      IsMaxOn score (finiteBarycentricFeasible v S x) w := by
  let K := finiteBarycentricFeasible v S x
  have hK : IsCompact K := finiteBarycentricFeasible_compact v S x
  obtain ⟨q,hq,hMax⟩ := hK.exists_isMaxOn h score.continuous.continuousOn
  let F := K ∩ {w | score w=score q}
  have hF : IsCompact F := hK.inter_right (isClosed_eq score.continuous continuous_const)
  have hfFace : IsExtreme ℝ K F := by
    refine ⟨Set.inter_subset_left,?_⟩
    intro a ha b hb u hu huSeg
    obtain ⟨p,r,hp,hr,hsum,rfl⟩ := huSeg
    refine ⟨ha,?_⟩
    have he : score (p • a+r • b)=score q := hu.2
    have haLe : score a≤score q := hMax ha
    have hbLe : score b≤score q := hMax hb
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
    have hz : p*(score q-score a)+r*(score q-score b)=0 := by
      calc
        _ = (p+r)*score q-(p*score a+r*score b) := by ring
        _ = 0 := by rw [hsum,he,one_mul,sub_self]
    exact (sub_eq_zero.mp (linear_positive_left_zero hp hr
      (sub_nonneg.mpr haLe) (sub_nonneg.mpr hbLe) hz)).symm
  obtain ⟨w,hw⟩ := hF.extremePoints_nonempty ⟨q,hq,rfl⟩
  exact ⟨w,hfFace.extremePoints_subset_extremePoints hw,
    fun t ht=>(hMax ht).trans_eq hw.1.2.symm⟩

/-- Record the barycenter, total mass, and every coordinate outside an
active support. Its injective instances list every basic feasible weight. -/
def finiteBarycentricRecord (v : J→I→ℝ) (B : Set J) :
    (J→ℝ) →L[ℝ] (ℝ × (I→ℝ) × (J→ℝ)) := by
  classical
  exact (posteriorDot (fun _=>1)).prod ((finiteBarycenterMap v).prod
    (ContinuousLinearMap.pi fun j=>if j∈B then 0 else ContinuousLinearMap.proj j))

theorem finiteBarycentricRecord_apply (v : J→I→ℝ) (B : Set J) (w : J→ℝ) :
    finiteBarycentricRecord v B w=(∑ j,w j,finiteBarycenterMap v w,fun j=>if j∈B then 0 else w j) := by
  classical
  simp only [finiteBarycentricRecord,ContinuousLinearMap.prod_apply,posteriorDot_apply,one_mul]
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  by_cases h : j∈B <;> simp [h]

theorem finiteBarycentricRecord_vertex_injective (v : J→I→ℝ) (S : Set J) (x : I→ℝ)
    {w : J→ℝ} (hw : w∈(finiteBarycentricFeasible v S x).extremePoints ℝ) :
    Injective (finiteBarycentricRecord v {j | w j≠0}) := by
  classical
  let B : Set J := {j | w j≠0}
  let R := finiteBarycentricRecord v B
  intro a b hab
  have hZ : R (w+(a-b))=R w := by rw [map_add,map_sub,hab,sub_self,add_zero]
  have hsum : ∑ j,(w+(a-b)) j=∑ j,w j := by
    simpa only [R,finiteBarycentricRecord_apply] using congrArg Prod.fst hZ
  have hmean : finiteBarycenterMap v (w+(a-b))=finiteBarycenterMap v w := by
    simpa only [R,finiteBarycentricRecord_apply] using congrArg (fun z=>z.2.1) hZ
  have hzero (j : J) (h : w j=0) : (w+(a-b)) j=0 := by
    have hJ := congrArg (fun z=>z.2.2 j) hZ
    have hn : j∉B := by exact fun hj=>hj h
    simpa only [R,finiteBarycentricRecord_apply,ite_eq_right hn,h] using hJ
  have hw' := finiteBarycentricFeasible_as_cells v S x ▸ hw
  have hEq : w=w+(a-b) := by
    apply linearTightPattern_vertex_determines _ _ hw'
    intro r hr
    change (finiteBaryRow v S r) w = finiteBaryBounds x r at hr
    change (finiteBaryRow v S r) (w+(a-b)) = finiteBaryBounds x r
    rcases r with ((j|j)|((false|true)|⟨i,(false|true)⟩))
    · have hh : w j=0 := by
        simpa [finiteBaryRow,finiteBaryBounds] using hr
      simp [finiteBaryRow,finiteBaryBounds,hzero j hh]
    · by_cases hj : j∈S
      · simp [finiteBaryRow,finiteBaryBounds,hj]
      · have hh : w j=0 := by
          simpa [finiteBaryRow,finiteBaryBounds,hj] using hr
        simp [finiteBaryRow,finiteBaryBounds,hj,hzero j hh]
    · change posteriorDot (fun _ : J => 1) (w+(a-b))=1
      change posteriorDot (fun _ : J => 1) w=1 at hr
      simp only [posteriorDot_apply,one_mul,hsum] at hr ⊢
      exact hr
    · change -(posteriorDot (fun _ : J => 1) (w+(a-b)))= -1
      change -(posteriorDot (fun _ : J => 1) w)= -1 at hr
      simp only [posteriorDot_apply,one_mul,hsum] at hr ⊢
      exact hr
    · exact (congrFun hmean i).trans hr
    · exact (congrArg Neg.neg (congrFun hmean i)).trans hr
  funext j
  have he := congrFun hEq j
  change w j = w j+(a j-b j) at he
  linarith

#print axioms finiteBarycentricFeasible_argmax_vertex
#print axioms finiteBarycentricRecord_vertex_injective
end FiniteBarycentricCandidates
section FiniteBarycentricSelector
set_option maxHeartbeats 2200000
open scoped Classical
variable {I J X : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace X]

def finiteBarycentricCandidate (v : J→I→ℝ) (B : Set J) (x : I→ℝ) : J→ℝ :=
  (finiteBarycentricRecord v B).toLinearMap.leftInverse (1,x,0)

theorem finiteBarycentricCandidate_continuous (v : J→I→ℝ) (B : Set J) :
    Continuous (finiteBarycentricCandidate v B) :=
  (LinearMap.continuous_of_finiteDimensional _).comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))

theorem finiteBarycentricCandidate_includes_vertex (v : J→I→ℝ) (S : Set J) (x : I→ℝ)
    {w : J→ℝ} (hw : w∈(finiteBarycentricFeasible v S x).extremePoints ℝ) :
    finiteBarycentricCandidate v {j | w j≠0} x=w := by
  let B : Set J := {j | w j≠0}
  let R := finiteBarycentricRecord v B
  have hw₀ : w∈finiteBarycentricFeasible v S x := hw.1
  have hZ : R w=(1,x,0) := by
    rw [show R=finiteBarycentricRecord v B from rfl,finiteBarycentricRecord_apply,hw₀.1.2,hw₀.2.2]
    refine Prod.ext ?_ ?_
    · rfl
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    by_cases h : w j=0 <;> simp [B,h]
  have hR : Injective R := finiteBarycentricRecord_vertex_injective v S x hw
  change R.toLinearMap.leftInverse (1,x,0)=w
  rw [← hZ]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hR) w

/-- Finite affine-coordinate selection; no compact measurable-section
selection theorem or completion of the source field is required. -/
theorem finiteBarycentric_measurable_max
    (v : J→I→ℝ) (p : X→I→ℝ) (hp : Measurable p)
    (S : X→Set J) (hS : ∀ j, MeasurableSet {x | j∈S x})
    (hne : ∀ x,(finiteBarycentricFeasible v (S x) (p x)).Nonempty)
    (score : (J→ℝ) →L[ℝ] ℝ) :
    ∃ w : X→J→ℝ, Measurable w ∧ ∀ x,w x∈finiteBarycentricFeasible v (S x) (p x) ∧
      IsMaxOn score (finiteBarycentricFeasible v (S x) (p x)) (w x) := by
  have hu : (univ : Set (Set J)).Countable := Set.to_countable _
  obtain ⟨s,hs⟩ := hu.exists_eq_range (Set.univ_nonempty (α := Set J))
  let W (n : ℕ) (x : X) := finiteBarycentricCandidate v (s n) (p x)
  have hW (n : ℕ) : Measurable (W n) :=
    (finiteBarycentricCandidate_continuous v (s n)).measurable.comp hp
  let G (x : X) (n : ℕ) := W n x∈finiteBarycentricFeasible v (S x) (p x)
  have hG (n : ℕ) : MeasurableSet {x | G x n} := by
    have he : {x | G x n} =
      ((W n) ⁻¹' finitePosteriorSet J) ∩
        ((⋂ j, {x | j∈S x} ∪ {x | W n x j=0}) ∩ {x | finiteBarycenterMap v (W n x)=p x}) := by
      ext x
      simp [G,finiteBarycentricFeasible,imp_iff_not_or] ; tauto
    rw [he]
    exact (hW n measurableSet_finitePosteriorSet).inter
      ((MeasurableSet.iInter fun j => (hS j).union
        (measurableSet_eq_fun ((measurable_pi_apply j).comp (hW n)) measurable_const)).inter
        (measurableSet_eq_fun ((finiteBarycenterMap v).continuous.measurable.comp (hW n)) hp))
  let E (x : X) (n : ℕ) := G x n ∧ ∀ m,G x m → score (W m x)≤score (W n x)
  have hE (n : ℕ) : MeasurableSet {x | E x n} := by
    have he : {x | E x n} = {x | G x n} ∩ ⋂ m, {x | G x m}ᶜ ∪
      {x | score (W m x)≤score (W n x)} := by
      ext x
      simp [E,imp_iff_not_or]
    rw [he]
    exact (hG n).inter (MeasurableSet.iInter fun m => (hG m).compl.union
      (measurableSet_le (score.continuous.measurable.comp (hW m))
        (score.continuous.measurable.comp (hW n))))
  have hfound (x : X) :
      ∃ n,G x n ∧ IsMaxOn score (finiteBarycentricFeasible v (S x) (p x)) (W n x) := by
    obtain ⟨w,hw,hwBest⟩ := finiteBarycentricFeasible_argmax_vertex v (S x) (p x) (hne x) score
    let B : Set J := {j | w j≠0}
    have hB : B∈range s := hs ▸ mem_univ B
    obtain ⟨n,hn⟩ := hB
    have he : W n x=w := by
      change finiteBarycentricCandidate v (s n) (p x)=w
      rw [hn]
      exact finiteBarycentricCandidate_includes_vertex v (S x) (p x) hw
    refine ⟨n,?_,?_⟩
    · change W n x∈finiteBarycentricFeasible v (S x) (p x)
      rw [he]
      exact hw.1
    · rw [he]
      exact hwBest
  obtain ⟨pick,hpick,hpicks⟩ := measurable_first_nat hE
  refine ⟨fun x=>W (pick x) x,?_ ,fun x=>?_⟩
  · have hU : Measurable (fun z : X×ℕ=>W z.2 z.1) :=
      measurable_from_prod_countable_left (fun n=>hW n)
    have hProd : Measurable (fun x : X=>(x,pick x)) := measurable_id.prodMk hpick
    exact show Measurable ((fun z : X×ℕ=>W z.2 z.1) ∘ (fun x : X=>(x,pick x))) from hU.comp hProd
  · obtain ⟨n,hn,hBest⟩ := hfound x
    have hE₀ := hpicks x ⟨n,hn,fun m hm=>hBest hm⟩
    exact ⟨hE₀.1,fun y hy=>(hBest hy).trans (hE₀.2 n hn)⟩

#print axioms finiteBarycentric_measurable_max
end FiniteBarycentricSelector
section PosteriorVariance
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Δ" => FinitePosteriorSimplex I

def posteriorCoordinate (i : I) (x : Δ) : ℝ := x.val i

theorem posteriorCoordinate_nonneg (i : I) (x : Δ) : 0≤posteriorCoordinate i x :=
  x.property.1 i

theorem posteriorCoordinate_le_one (i : I) (x : Δ) : posteriorCoordinate i x≤1 := by
  rw [← x.property.2]
  exact Finset.single_le_sum (fun j _=>x.property.1 j) (Finset.mem_univ i)

theorem posteriorCoordinate_measurable (i : I) : Measurable (posteriorCoordinate i) :=
  (measurable_pi_apply i).comp measurable_subtype_coe

theorem posterior_bound_integrable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {f : Z→ℝ} (hf : Measurable f) (h0 : ∀ z,0≤f z) (h1 : ∀ z,f z≤1) :
    Integrable f μ := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact ae_of_all _ fun z=> by rw [Real.norm_eq_abs,abs_of_nonneg (h0 z)]; exact h1 z

theorem posterior_mul_le_one {x y : ℝ} (hx : x≤1) (hy : y≤1) (hy0 : 0≤y) : x*y≤1 := by
  simpa only [one_mul] using (mul_le_mul hx hy hy0 (zero_le_one : (0:ℝ)≤1))

theorem martingale_cross_moment
    {a b : Measure Δ} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (Δ×Δ)} [IsFiniteMeasure m] (hM : IsPosteriorMartingale a b m) (i : I) :
    (∫ z,posteriorCoordinate i z.1 * posteriorCoordinate i z.2 ∂m) =
      ∫ x,(posteriorCoordinate i x)^2 ∂a := by
  let f := posteriorCoordinate i
  have hf := posteriorCoordinate_measurable i
  let g := posteriorCoordWeight i
  have hg := posteriorCoordWeight_measurable i
  have h0 := posteriorCoordinate_nonneg i
  have h1 := posteriorCoordinate_le_one i
  have hfi : Integrable (fun z : Δ×Δ=>f z.1*f z.2) m :=
    posterior_bound_integrable ((hf.comp measurable_fst).mul (hf.comp measurable_snd))
      (fun z=>mul_nonneg (h0 z.1) (h0 z.2))
      (fun z=>posterior_mul_le_one (h1 z.1) (h1 z.2) (h0 z.2))
  have hfa : Integrable (fun x : Δ=>f x^2) a :=
    posterior_bound_integrable (hf.pow_const _)
      (fun x=>sq_nonneg _) (fun x=>by rw [pow_two]; exact posterior_mul_le_one (h1 x) (h1 x) (h0 x))
  have hh := congrArg (fun μ : Measure Δ=>∫⁻ x,g x ∂μ) (hM.2.2 i)
  change (∫⁻ x,g x ∂((m.withDensity (fun z=>g z.2)).map Prod.fst))=
    ∫⁻ x,g x ∂a.withDensity g at hh
  have hg2 : Measurable (fun y : Δ×Δ=>g y.2) := hg.comp measurable_snd
  have hg1 : Measurable (fun y : Δ×Δ=>g y.1) := hg.comp measurable_fst
  rw [lintegral_map hg measurable_fst,
    lintegral_withDensity_eq_lintegral_mul m hg2 hg1,lintegral_withDensity_eq_lintegral_mul a hg hg] at hh
  have he₁ : 0 ≤ ∫ z : Δ×Δ,f z.1*f z.2 ∂m := integral_nonneg (fun z=>mul_nonneg (h0 z.1) (h0 z.2))
  have he₂ : 0 ≤ ∫ x : Δ,f x^2 ∂a := integral_nonneg (fun _=>sq_nonneg _)
  apply (ENNReal.ofReal_eq_ofReal_iff he₁ he₂).mp
  rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun z=>mul_nonneg (h0 z.1) (h0 z.2)),
    ofReal_integral_eq_lintegral_ofReal hfa (ae_of_all _ fun _=>sq_nonneg _)]
  change (∫⁻ z : Δ×Δ,ENNReal.ofReal (f z.1*f z.2) ∂m) =
    ∫⁻ x : Δ,ENNReal.ofReal (f x^2) ∂a
  have hL (z : Δ×Δ) : ENNReal.ofReal (f z.1*f z.2)=g z.2*g z.1 := by
    rw [ENNReal.ofReal_mul (h0 z.1),mul_comm]
    rfl
  have hR (x : Δ) : ENNReal.ofReal (f x^2)=g x*g x := by
    rw [pow_two,ENNReal.ofReal_mul (h0 x)]
    rfl
  simp_rw [hL,hR]
  exact hh

theorem martingale_variance_identity
    {a b : Measure Δ} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (Δ×Δ)} [IsFiniteMeasure m] (hM : IsPosteriorMartingale a b m) (i : I) :
    (∫ z,(posteriorCoordinate i z.2 - posteriorCoordinate i z.1)^2 ∂m) =
      (∫ y,(posteriorCoordinate i y)^2 ∂b) - ∫ x,(posteriorCoordinate i x)^2 ∂a := by
  let f := posteriorCoordinate i
  have hf := posteriorCoordinate_measurable i
  have h0 := posteriorCoordinate_nonneg i
  have h1 := posteriorCoordinate_le_one i
  have hsq (x : Δ) : f x ^ 2 ≤ 1 := by rw [pow_two]; exact posterior_mul_le_one (h1 x) (h1 x) (h0 x)
  have hmi (r : Δ×Δ→Δ) (hr : Measurable r) : Integrable (fun z=>f (r z)^2) m :=
    posterior_bound_integrable ((hf.comp hr).pow_const _) (fun _=>sq_nonneg _) (fun z=>hsq (r z))
  have hmul : Integrable (fun z : Δ×Δ=>f z.1*f z.2) m :=
    posterior_bound_integrable ((hf.comp measurable_fst).mul (hf.comp measurable_snd))
      (fun z=>mul_nonneg (h0 z.1) (h0 z.2)) (fun z=>posterior_mul_le_one (h1 z.1) (h1 z.2) (h0 z.2))
  have hF : (∫ z : Δ×Δ,f z.1^2 ∂m)=∫ x : Δ,f x^2 ∂a := by
    have h := integral_map (μ := m) measurable_fst.aemeasurable ((hf.pow_const 2).aestronglyMeasurable)
    rw [show m.map Prod.fst=a from hM.1] at h
    exact h.symm
  have hS : (∫ z : Δ×Δ,f z.2^2 ∂m)=∫ x : Δ,f x^2 ∂b := by
    have h := integral_map (μ := m) measurable_snd.aemeasurable ((hf.pow_const 2).aestronglyMeasurable)
    rw [show m.map Prod.snd=b from hM.2.1] at h
    exact h.symm
  have hC : (∫ z : Δ×Δ,f z.1*f z.2 ∂m)=∫ x : Δ,f x^2 ∂a := martingale_cross_moment hM i
  change (∫ z : Δ×Δ,(f z.2-f z.1)^2 ∂m)=_
  simp_rw [show ∀ z : Δ×Δ,(f z.2-f z.1)^2=f z.2^2+f z.1^2-2*(f z.1*f z.2) from fun z=>by ring]
  have hsub := integral_sub ((hmi Prod.snd measurable_snd).add (hmi Prod.fst measurable_fst))
    (hmul.const_mul (2:ℝ))
  simp only [Pi.add_apply] at hsub
  rw [hsub,integral_add (hmi Prod.snd measurable_snd) (hmi Prod.fst measurable_fst),
    integral_const_mul,hF,hS,hC]
  change ((∫ x,f x^2 ∂b)+(∫ x,f x^2 ∂a)-2*(∫ x,f x^2 ∂a)) =
    (∫ x,f x^2 ∂b)-(∫ x,f x^2 ∂a)
  ring

theorem opposite_posterior_martingales_same_law
    {a b : Measure Δ} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m n : Measure (Δ×Δ)} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hM : IsPosteriorMartingale a b m) (hN : IsPosteriorMartingale b a n) : a=b := by
  have hAE (i : I) : ∀ᵐ z ∂m,posteriorCoordinate i z.1=posteriorCoordinate i z.2 := by
    have h1 := martingale_variance_identity hM i
    have h2 := martingale_variance_identity hN i
    have hp : 0 ≤ ∫ z,(posteriorCoordinate i z.2 - posteriorCoordinate i z.1)^2 ∂m :=
      integral_nonneg (fun _=>sq_nonneg _)
    have hq : 0 ≤ ∫ z,(posteriorCoordinate i z.2 - posteriorCoordinate i z.1)^2 ∂n :=
      integral_nonneg (fun _=>sq_nonneg _)
    have hZ : (∫ z,(posteriorCoordinate i z.2 - posteriorCoordinate i z.1)^2 ∂m)=0 := by
      linarith
    have hm : Integrable (fun z : Δ×Δ=>(posteriorCoordinate i z.2 - posteriorCoordinate i z.1)^2) m := by
      refine posterior_bound_integrable (((posteriorCoordinate_measurable i).comp measurable_snd).sub
        ((posteriorCoordinate_measurable i).comp measurable_fst) |>.pow_const 2) (fun _=>sq_nonneg _) ?_
      intro z
      have h₁ := posteriorCoordinate_nonneg i z.1
      have h₂ := posteriorCoordinate_nonneg i z.2
      have h₃ := posteriorCoordinate_le_one i z.1
      have h₄ := posteriorCoordinate_le_one i z.2
      have h₅ : |posteriorCoordinate i z.2 - posteriorCoordinate i z.1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have h₆ := posterior_mul_le_one h₅ h₅ (abs_nonneg _)
      rw [← pow_two, sq_abs] at h₆
      exact h₆
    have he := (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hm).mp hZ
    filter_upwards [he] with z hz
    change (posteriorCoordinate i z.2-posteriorCoordinate i z.1)^2=0 at hz
    exact (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp hz)).symm
  have hpair : (Prod.fst : Δ×Δ→Δ)=ᵐ[m] Prod.snd := by
    filter_upwards [ae_all_iff.mpr hAE] with z hz
    exact Subtype.ext (funext hz)
  exact hM.1.symm.trans ((Measure.map_congr hpair).trans hM.2.1)

#print axioms martingale_variance_identity
#print axioms opposite_posterior_martingales_same_law
end PosteriorVariance
section ConditionalPosteriorMenus
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Δ" => FinitePosteriorSimplex I

def posteriorMenuValue (menu : FinitePosteriorMenu I) (x : Δ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun u : MenuAction menu=>posteriorDot (menu.payoff u) x.val)

theorem posteriorMenuValue_continuous (menu : FinitePosteriorMenu I) :
    Continuous (posteriorMenuValue menu) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty
    (fun u _ => (posteriorDot (menu.payoff u)).continuous.comp continuous_subtype_val)

theorem posteriorMenuValue_payoff_le (menu : FinitePosteriorMenu I) (x : Δ) (u : MenuAction menu) :
    posteriorDot (menu.payoff u) x.val≤posteriorMenuValue menu x :=
  Finset.le_sup' (fun v=>posteriorDot (menu.payoff v) x.val) (Finset.mem_univ u)

theorem posteriorMenuValue_iff_optimal {k : ℕ} (panel : Fin k→FinitePosteriorMenu I)
    (j : Fin k) (x : Δ) (u : MenuAction (panel j)) :
    posteriorDot ((panel j).payoff u) x.val=posteriorMenuValue (panel j) x ↔
      posteriorActionOptimal panel x.val j u := by
  constructor
  · intro h v
    rw [h]
    exact posteriorMenuValue_payoff_le (panel j) x v
  · intro h
    exact (posteriorMenuValue_payoff_le _ _ _).antisymm (Finset.sup'_le _ _ (fun v _=>h v))

instance posteriorSimplex_compact : CompactSpace Δ :=
  isCompact_iff_compactSpace.mp (finitePosteriorSet_compact (I := I))

theorem continuous_on_finite_posterior_integrable (μ : Measure Δ) [IsFiniteMeasure μ]
    {f : Δ→ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M,hM⟩ := (isCompact_range hf.norm).bddAbove
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable M
    (ae_of_all _ fun x=>hM (mem_range_self x))

local instance : Nonempty Δ :=
  ⟨⟨fun _=>((Fintype.card I:ℝ)⁻¹),fun _=>inv_nonneg.mpr (Nat.cast_nonneg _),by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card I≠0)⟩⟩

theorem posteriorConditionalKernel_disintegrate {a b : Measure (FinitePosteriorSimplex I)} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (FinitePosteriorSimplex I × FinitePosteriorSimplex I)} [IsFiniteMeasure m]
    (hM : IsPosteriorMartingale a b m) : a ⊗ₘ m.condKernel=m := by
  rw [← hM.1]
  exact m.disintegrate m.condKernel

theorem posteriorConditionalKernel_barycenter_ENN {a b : Measure (FinitePosteriorSimplex I)} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (FinitePosteriorSimplex I × FinitePosteriorSimplex I)} [IsFiniteMeasure m]
    (hM : IsPosteriorMartingale a b m) :
    ∀ᵐ (x : Δ) ∂a,∀ (i : I),(∫⁻ (y : Δ),posteriorCoordWeight i y ∂(m.condKernel x))
      =posteriorCoordWeight i x := by
  apply ae_all_iff.mpr
  intro i
  let k : Kernel Δ Δ := m.condKernel
  let g := posteriorCoordWeight i
  have hg := posteriorCoordWeight_measurable i
  let f (x : Δ) := ∫⁻ y,g y ∂k x
  have hf : Measurable f := hg.lintegral_kernel
  have he : a.withDensity f=a.withDensity g := by
    ext1 E hE
    rw [withDensity_apply _ hE]
    change (∫⁻ x in E,∫⁻ y,g y ∂k x ∂a)=_
    have h₀ : ∫⁻ z in E×ˢ (univ : Set Δ),g z.2 ∂(a ⊗ₘ k)=
        ∫⁻ x in E,∫⁻ y,g y ∂k x ∂a := by
      simpa only [Measure.restrict_univ] using
        (Measure.setLIntegral_compProd (μ := a) (κ := k) (show Measurable (fun z : Δ×Δ=>g z.2) from
          hg.comp measurable_snd) hE MeasurableSet.univ)
    rw [← h₀,posteriorConditionalKernel_disintegrate hM,
      show E×ˢ (univ : Set Δ)=Prod.fst ⁻¹' E from by ext z; simp]
    rw [← withDensity_apply _ (measurable_fst hE),← Measure.fst_apply hE,hM.2.2 i]
  have h := Measure.rnDeriv_withDensity a hf
  rw [he] at h
  exact h.symm.trans (Measure.rnDeriv_withDensity a hg)

theorem posteriorConditionalKernel_barycenter_real {a b : Measure (FinitePosteriorSimplex I)} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (FinitePosteriorSimplex I × FinitePosteriorSimplex I)} [IsFiniteMeasure m]
    (hM : IsPosteriorMartingale a b m) :
    ∀ᵐ x ∂a,∀ i,(∫ (y : Δ),posteriorCoordinate i y ∂(m.condKernel x))=posteriorCoordinate i x := by
  filter_upwards [posteriorConditionalKernel_barycenter_ENN hM] with x hx i
  let g := posteriorCoordWeight i
  have h : (fun y : Δ => (g y).toReal)=posteriorCoordinate i := by
    funext y
    exact ENNReal.toReal_ofReal (posteriorCoordinate_nonneg i y)
  rw [← h,integral_toReal (posteriorCoordWeight_measurable i).aemeasurable
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),hx i]

theorem posteriorConditionalKernel_dot {a b : Measure (FinitePosteriorSimplex I)} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (FinitePosteriorSimplex I × FinitePosteriorSimplex I)} [IsFiniteMeasure m]
    (hM : IsPosteriorMartingale a b m) :
    ∀ᵐ (x : Δ) ∂a,∀ u : I→ℝ,(∫ (y : Δ),posteriorDot u y.val ∂(m.condKernel x))=posteriorDot u x.val := by
  filter_upwards [posteriorConditionalKernel_barycenter_real hM] with x hx u
  simp only [posteriorDot_apply]
  rw [integral_finsetSum Finset.univ]
  · exact Finset.sum_congr rfl fun i _=> (integral_const_mul _ _).trans (congrArg (u i * ·) (hx i))
  · intro i _
    exact (continuous_on_finite_posterior_integrable _ ((continuous_apply i).comp continuous_subtype_val)).const_mul _

theorem posteriorMenu_conditionalJensen {a b : Measure (FinitePosteriorSimplex I)} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (FinitePosteriorSimplex I × FinitePosteriorSimplex I)} [IsFiniteMeasure m]
    (hM : IsPosteriorMartingale a b m)
    (menu : FinitePosteriorMenu I) :
    ∀ᵐ (x : Δ) ∂a, posteriorMenuValue menu x ≤
      ∫ y,posteriorMenuValue menu y ∂(m.condKernel x) := by
  filter_upwards [posteriorConditionalKernel_dot hM] with x hx
  let panel : Fin 1→FinitePosteriorMenu I := fun _=>menu
  obtain ⟨u,hu⟩ := posteriorActionOptimal_exists panel x.val 0
  have he := (posteriorMenuValue_iff_optimal panel 0 x u).mpr hu
  change posteriorDot (menu.payoff u) x.val=posteriorMenuValue menu x at he
  rw [← he,← hx]
  apply integral_mono
  · exact continuous_on_finite_posterior_integrable _ ((posteriorDot _).continuous.comp continuous_subtype_val)
  · exact continuous_on_finite_posterior_integrable _ (posteriorMenuValue_continuous menu)
  · exact fun y=>posteriorMenuValue_payoff_le menu y u

#print axioms posteriorConditionalKernel_barycenter_real
#print axioms posteriorConditionalKernel_dot
#print axioms posteriorMenu_conditionalJensen
end ConditionalPosteriorMenus
section PreservingPosteriorTests
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Δ" => FinitePosteriorSimplex I
local instance : Nonempty Δ :=
  ⟨⟨fun _=>((Fintype.card I:ℝ)⁻¹),fun _=>inv_nonneg.mpr (Nat.cast_nonneg _),by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card I≠0)⟩⟩

theorem finiteMeasure_integrable_of_compact_domain
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν] {f : Z→ℝ} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨M,hM⟩ := (isCompact_range hf.norm).bddAbove
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable M
    (ae_of_all _ fun x=>hM (mem_range_self x))

theorem posterior_conditional_integral_report
    {a b : Measure Δ} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (Δ×Δ)} [IsFiniteMeasure m] (hM : IsPosteriorMartingale a b m)
    {f : Δ→ℝ} (hf : Continuous f) :
    (∫ x,∫ y,f y ∂(m.condKernel x) ∂a)=∫ y,f y ∂b := by
  have h := Measure.integral_compProd (μ := a) (κ := m.condKernel)
    (finiteMeasure_integrable_of_compact_domain (a ⊗ₘ m.condKernel) (hf.comp continuous_snd))
  rw [posteriorConditionalKernel_disintegrate hM] at h
  have hs := integral_map (μ := m) measurable_snd.aemeasurable hf.measurable.aestronglyMeasurable
  rw [show m.map Prod.snd=b from hM.2.1] at hs
  exact h.symm.trans hs.symm

theorem posterior_conditional_integral_integrable
    {a b : Measure Δ} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (Δ×Δ)} [IsFiniteMeasure m] (hM : IsPosteriorMartingale a b m)
    {f : Δ→ℝ} (hf : Continuous f) :
    Integrable (fun x=>∫ y,f y ∂(m.condKernel x)) a := by
  have hs : m.condKernel ∘ₘ a=b := by
    rw [← Measure.snd_compProd,posteriorConditionalKernel_disintegrate hM,hM.2.1]
  have hI := continuous_on_finite_posterior_integrable b hf
  rw [← hs] at hI
  exact (Measure.integrable_integral_norm_of_integrable_comp hI).mono
    (hf.measurable.stronglyMeasurable.integral_kernel (κ := m.condKernel)).aestronglyMeasurable
    (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
      exact norm_integral_le_integral_norm _)

theorem posterior_conditional_zero_coordinates
    {a b : Measure Δ} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (Δ×Δ)} [IsFiniteMeasure m] (hM : IsPosteriorMartingale a b m) :
    ∀ᵐ x ∂a,∀ᵐ y ∂(m.condKernel x),∀ i,x.val i=0→y.val i=0 := by
  filter_upwards [posteriorConditionalKernel_barycenter_ENN hM] with x hx
  apply ae_all_iff.mpr
  intro i
  by_cases h : x.val i=0
  · have he : ∫⁻ y,posteriorCoordWeight i y ∂(m.condKernel x)=0 := by
      rw [hx i,posteriorCoordWeight,h,ENNReal.ofReal_zero]
    have he' := (lintegral_eq_zero_iff (posteriorCoordWeight_measurable i)).mp he
    filter_upwards [he'] with y hy _
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (y.property.1 i)
  · exact ae_of_all _ (fun _ hh=> (h hh).elim)

theorem posterior_value_decision_test_monotone
    {a b : Measure Δ} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (Δ×Δ)} [IsFiniteMeasure m] (hM : IsPosteriorMartingale a b m)
    (menu : FinitePosteriorMenu I) :
    (∫ x,posteriorMenuValue menu x ∂a)≤∫ y,posteriorMenuValue menu y ∂b := by
  have hC := posteriorMenuValue_continuous menu
  rw [← posterior_conditional_integral_report hM hC]
  exact integral_mono_ae (continuous_on_finite_posterior_integrable a hC)
    (posterior_conditional_integral_integrable hM hC) (posteriorMenu_conditionalJensen hM menu)

theorem posterior_preserves_tests_iff_cell
    {a b : Measure Δ} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    {m : Measure (Δ×Δ)} [IsFiniteMeasure m] (hM : IsPosteriorMartingale a b m)
    {K : ℕ} (panel : Fin K→FinitePosteriorMenu I) :
    (∀ j, (∫ x,posteriorMenuValue (panel j) x ∂a)=∫ y,posteriorMenuValue (panel j) y ∂b) ↔
      ∀ᵐ z ∂m,z.2.val∈preservingMenuCell panel z.1 := by
  have hCond := posteriorConditionalKernel_disintegrate hM
  have hEq (j : Fin K) :
      ((∫ x,posteriorMenuValue (panel j) x ∂a)=∫ y,posteriorMenuValue (panel j) y ∂b) ↔
        ∀ᵐ x ∂a,posteriorMenuValue (panel j) x =
           ∫ y,posteriorMenuValue (panel j) y ∂(m.condKernel x) := by
    have hC := posteriorMenuValue_continuous (panel j)
    rw [← posterior_conditional_integral_report hM hC]
    exact integral_eq_iff_of_ae_le (continuous_on_finite_posterior_integrable _ hC)
      (posterior_conditional_integral_integrable hM hC) (posteriorMenu_conditionalJensen hM (panel j))
  rw [← hCond,Measure.ae_compProd_iff (posteriorCellGraph_measurable panel)]
  constructor
  · intro h
    have he := ae_all_iff.mpr (fun j=>(hEq j).mp (h j))
    filter_upwards [posterior_conditional_zero_coordinates hM,posteriorConditionalKernel_dot hM,he]
      with x hx₀ hxME hxEF
    have ho : ∀ᵐ y ∂(m.condKernel x),∀ j u,posteriorActionOptimal panel x.val j u →
        posteriorActionOptimal panel y.val j u := by
      apply ae_all_iff.mpr
      intro j
      apply ae_all_iff.mpr
      intro u
      by_cases hOpt : posteriorActionOptimal panel x.val j u
      · have h₂ := (posteriorMenuValue_iff_optimal panel j x u).mpr hOpt
        have hA : ∀ᵐ y ∂(m.condKernel x),
            posteriorDot ((panel j).payoff u) y.val=posteriorMenuValue (panel j) y := by
          apply (integral_eq_iff_of_ae_le
            (continuous_on_finite_posterior_integrable _ ((posteriorDot _).continuous.comp continuous_subtype_val))
            (continuous_on_finite_posterior_integrable _ (posteriorMenuValue_continuous _))
            (ae_of_all _ fun y=>posteriorMenuValue_payoff_le (panel j) y u)).mp
          exact (hxME _).trans (h₂.trans (hxEF j))
        exact hA.mono (fun y hy _ => (posteriorMenuValue_iff_optimal panel j y u).mp hy)
      · exact ae_of_all _ fun _ hu=>(hOpt hu).elim
    exact (hx₀.and ho).mono (fun y h=>⟨y.property,h.1,h.2⟩)
  · intro h j
    apply (hEq j).mpr
    filter_upwards [h,posteriorConditionalKernel_dot hM] with x hx hc
    obtain ⟨u,hu⟩ := posteriorActionOptimal_exists panel x.val j
    have he : (fun y : Δ=>posteriorDot ((panel j).payoff u) y.val) =ᵐ[(m.condKernel x)]
        posteriorMenuValue (panel j) := hx.mono
      (fun y hy=>(posteriorMenuValue_iff_optimal panel j y u).mpr (hy.2.2 j u hu))
    exact ((posteriorMenuValue_iff_optimal panel j x u).mpr hu).symm.trans
      ((hc _).symm.trans (integral_congr_ae he))

#print axioms posterior_preserves_tests_iff_cell
end PreservingPosteriorTests
section PosteriorVertexWeights
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I)
local notation "Δ" => FinitePosteriorSimplex I

def posteriorVertexSet : Set (I→ℝ) :=
  ⋃ x : Δ, (preservingMenuCell panel x).extremePoints ℝ

abbrev PosteriorVertex := ↥(posteriorVertexSet panel)

instance posteriorVertex_finite : Finite (PosteriorVertex panel) :=
  (preservingMenuCell_vertices_global_finite panel).to_subtype

noncomputable instance posteriorVertex_fintype : Fintype (PosteriorVertex panel) :=
  Fintype.ofFinite _

noncomputable instance posteriorVertex_decidableEq : DecidableEq (PosteriorVertex panel) :=
  Classical.decEq _

instance posteriorVertex_nonempty : Nonempty (PosteriorVertex panel) := by
  let x : Δ := ⟨fun _=>((Fintype.card I:ℝ)⁻¹), fun _=> inv_nonneg.mpr (Nat.cast_nonneg _),by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card I≠0)⟩
  obtain ⟨v,hv⟩ := (preservingMenuCell_compact panel x).extremePoints_nonempty
    ⟨x.val,self_mem_preservingMenuCell panel x⟩
  exact ⟨⟨v,mem_iUnion.mpr ⟨x,hv⟩⟩⟩

def posteriorVertexPoint (v : PosteriorVertex panel) : Δ :=
  ⟨v.val,by
    obtain ⟨x,hx⟩ := mem_iUnion.mp v.property
    exact hx.1.1⟩

theorem posteriorVertexPoint_injective : Injective (posteriorVertexPoint panel) :=
  fun _ _ h=>Subtype.ext (congrArg (fun y : Δ=>y.val) h)

theorem posteriorVertexPoint_cell_singleton (v : PosteriorVertex panel) :
    preservingMenuCell panel (posteriorVertexPoint panel v)={v.val} := by
  obtain ⟨x,hx⟩ := mem_iUnion.mp v.property
  exact (preservingMenuCell_vertex_iff_singleton panel x _ hx.1).mp hx

def posteriorAllowedVertices (x : Δ) : Set (PosteriorVertex panel) :=
  {v | v.val∈preservingMenuCell panel x}

theorem posteriorAllowedVertices_eq_literal (x : Δ) (v : PosteriorVertex panel) :
    v∈posteriorAllowedVertices panel x ↔ v.val∈(preservingMenuCell panel x).extremePoints ℝ := by
  constructor
  · intro h
    exact (preservingMenuCell_vertex_iff_singleton panel x (posteriorVertexPoint panel v) h).mpr
      (posteriorVertexPoint_cell_singleton panel v)
  · exact fun h=>h.1

theorem posteriorAllowedVertices_measurable (v : PosteriorVertex panel) :
    MeasurableSet {x : Δ | v∈posteriorAllowedVertices panel x} :=
  (measurable_id.prodMk (measurable_const (a := posteriorVertexPoint panel v)))
    (posteriorCellGraph_measurable panel)

def posteriorBarycentricWeights (x : Δ) : Set (PosteriorVertex panel→ℝ) :=
  finiteBarycentricFeasible (fun v : PosteriorVertex panel=>v.val)
    (posteriorAllowedVertices panel x) x.val

theorem posteriorBarycentricWeights_nonempty (x : Δ) : (posteriorBarycentricWeights panel x).Nonempty := by
  classical
  let U : Set (I→ℝ) := (preservingMenuCell panel x).extremePoints ℝ
  let F := (preservingMenuCell_vertices_finite panel x).toFinset
  have hF : (F:Set (I→ℝ))=U := Set.Finite.coe_toFinset _
  have hx : x.val∈convexHull ℝ (F:Set (I→ℝ)) := by
    rw [hF,preservingMenuCell_convexHull_vertices panel x]
    exact self_mem_preservingMenuCell panel x
  obtain ⟨w,h0,h1,hmean⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hx
  let prefer (v : PosteriorVertex panel) := if v∈posteriorAllowedVertices panel x then w v.val else 0
  let A := Finset.univ.filter (fun v : PosteriorVertex panel=>v∈posteriorAllowedVertices panel x)
  have hImage : A.image Subtype.val=F := by
    ext y
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      have hv' := (Finset.mem_filter.mp hv).2
      exact (preservingMenuCell_vertices_finite panel x).mem_toFinset.mpr
        ((posteriorAllowedVertices_eq_literal panel x v).mp hv')
    · intro h
      have h' := (preservingMenuCell_vertices_finite panel x).mem_toFinset.mp h
      let v : PosteriorVertex panel := ⟨y,mem_iUnion.mpr ⟨x,h'⟩⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(posteriorAllowedVertices_eq_literal panel x v).mpr h'⟩,rfl⟩
  have hSum (f : (I→ℝ)→ℝ) :
      ∑ v∈A,f v.val=∑ y∈F,f y := by
    rw [← hImage]
    exact (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
  refine ⟨prefer,⟨⟨fun v=>?_ ,?_⟩,fun v hv=>ite_eq_right hv,?_⟩⟩
  · by_cases hv : v∈posteriorAllowedVertices panel x
    · simpa [prefer,hv] using h0 v.val
        ((preservingMenuCell_vertices_finite panel x).mem_toFinset.mpr
          ((posteriorAllowedVertices_eq_literal panel x v).mp hv))
    · simp [prefer,hv]
  · unfold prefer
    rw [← Finset.sum_filter]
    exact (hSum w).trans h1
  · funext i
    rw [finiteBarycenterMap_apply]
    have hMean := congrFun hmean i
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul] at hMean
    simp only [prefer,ite_mul,zero_mul]
    rw [← Finset.sum_filter]
    exact (hSum (fun y=>w y*y i)).trans hMean

theorem posteriorBarycentricWeights_measurable_max (reward : PosteriorVertex panel→ℝ) :
    ∃ w : Δ→PosteriorVertex panel→ℝ, Measurable w ∧ ∀ x,w x∈posteriorBarycentricWeights panel x ∧
      IsMaxOn (posteriorDot reward) (posteriorBarycentricWeights panel x) (w x) :=
  finiteBarycentric_measurable_max (fun v : PosteriorVertex panel=>v.val)
    Subtype.val measurable_subtype_coe (posteriorAllowedVertices panel)
    (posteriorAllowedVertices_measurable panel) (posteriorBarycentricWeights_nonempty panel)
    (posteriorDot reward)

#print axioms posteriorBarycentricWeights_measurable_max
end PosteriorVertexWeights
section PhysicalPosteriorVertexSplit
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I)
local notation "Δ" => FinitePosteriorSimplex I

def posteriorVertexSplitKernel
    (panel : Fin k→FinitePosteriorMenu I) (w : FinitePosteriorSimplex I→PosteriorVertex panel→ℝ)
    (hw : Measurable w) : Kernel (FinitePosteriorSimplex I) (FinitePosteriorSimplex I) :=
  ⟨fun x=>∑ v : PosteriorVertex panel,ENNReal.ofReal (w x v) • Measure.dirac (posteriorVertexPoint panel v),
    Measure.measurable_of_measurable_coe _ (by
      intro E _hE
      simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
      exact Finset.measurable_sum _ (fun v _=>
        (((measurable_pi_apply v).comp hw).ennreal_ofReal).mul measurable_const))⟩

variable (w : FinitePosteriorSimplex I→PosteriorVertex panel→ℝ) (hw : Measurable w)

local notation "K" => posteriorVertexSplitKernel panel w hw

variable (hf : ∀ x : FinitePosteriorSimplex I,w x∈posteriorBarycentricWeights panel x)
include hf

theorem posteriorVertexSplitKernel_isMarkov : IsMarkovKernel K := by
  constructor
  intro x
  constructor
  change (∑ v : PosteriorVertex panel,ENNReal.ofReal (w x v) • Measure.dirac (posteriorVertexPoint panel v)) univ=1
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun v _=>(hf x).1.1 v),(hf x).1.2,ENNReal.ofReal_one]

omit hf in
theorem posteriorVertexSplitKernel_lintegral (x : Δ) (f : Δ→ℝ≥0∞) (hf₀ : Measurable f) :
    (∫⁻ y,f y ∂(K x))=∑ v : PosteriorVertex panel,ENNReal.ofReal (w x v)*f (posteriorVertexPoint panel v) := by
  change (∫⁻ y,f y ∂(∑ v : PosteriorVertex panel,ENNReal.ofReal (w x v) • Measure.dirac (posteriorVertexPoint panel v)))=_
  rw [lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure,smul_eq_mul,lintegral_dirac' _ hf₀]

omit hf in
theorem posteriorVertexSplitKernel_formula (a : Measure Δ) :
    K ∘ₘ a = ∑ v : PosteriorVertex panel,(∫⁻ x,ENNReal.ofReal (w x v) ∂a) • Measure.dirac (posteriorVertexPoint panel v) := by
  ext1 E hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable K),Measure.finsetSum_apply]
  change (∫⁻ x,(∑ v : PosteriorVertex panel,ENNReal.ofReal (w x v) • Measure.dirac (posteriorVertexPoint panel v)) E ∂a)=_
  simp_rw [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  rw [lintegral_finsetSum Finset.univ]
  · exact Finset.sum_congr rfl (fun v _=>lintegral_mul_const _ (((measurable_pi_apply v).comp hw).ennreal_ofReal))
  · exact fun v _=>(((measurable_pi_apply v).comp hw).ennreal_ofReal).mul measurable_const

theorem posteriorVertexSplitKernel_mean (x : Δ) (i : I) :
    (∫⁻ (y : Δ),posteriorCoordWeight i y ∂(K x))=posteriorCoordWeight i x := by
  rw [posteriorVertexSplitKernel_lintegral panel w hw _ _ (posteriorCoordWeight_measurable i)]
  have hm := congrFun (hf x).2.2 i
  rw [finiteBarycenterMap_apply] at hm
  change ∑ v : PosteriorVertex panel,ENNReal.ofReal (w x v)*ENNReal.ofReal (v.val i)=ENNReal.ofReal (x.val i)
  have hn (v : PosteriorVertex panel) : 0≤v.val i := (posteriorVertexPoint panel v).property.1 i
  rw [← hm,ENNReal.ofReal_sum_of_nonneg (fun v _=>mul_nonneg ((hf x).1.1 v) (hn v))]
  exact Finset.sum_congr rfl fun v _=> (ENNReal.ofReal_mul ((hf x).1.1 v)).symm

theorem posteriorVertexSplitKernel_carries_cell (x : Δ) :
    ∀ᵐ (y : Δ) ∂(K x),y.val∈preservingMenuCell panel x := by
  classical
  let E := {y : Δ | y.val∈preservingMenuCell panel x}
  have hE : MeasurableSet E := by
    rw [show E = Subtype.val ⁻¹' preservingMenuCell panel x from rfl]
    exact measurable_subtype_coe (preservingMenuCell_compact panel x).isClosed.measurableSet
  apply ae_iff.mpr
  change (K x) Eᶜ=0
  change (∑ v : PosteriorVertex panel,ENNReal.ofReal (w x v) • Measure.dirac (posteriorVertexPoint panel v)) Eᶜ=0
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro v _
  rw [Measure.smul_apply,smul_eq_mul]
  by_cases hv : v∈posteriorAllowedVertices panel x
  · have hm : posteriorVertexPoint panel v∈E := hv
    rw [Measure.dirac_apply' _ hE.compl,Set.indicator_of_notMem (by simpa [mem_compl_iff] using hm),
      mul_zero]
  · rw [(hf x).2.1 v hv,ENNReal.ofReal_zero,zero_mul]

theorem posteriorVertexSplitKernel_martingale (a : Measure Δ) [IsProbabilityMeasure a] :
    IsPosteriorMartingale a (K ∘ₘ a) (a ⊗ₘ K) := by
  letI := posteriorVertexSplitKernel_isMarkov panel w hw hf
  refine ⟨Measure.fst_compProd _ _,Measure.snd_compProd _ _,fun i=>?_⟩
  ext1 E hE
  rw [Measure.fst_apply hE,withDensity_apply _ (measurable_fst hE),withDensity_apply _ hE,
    show Prod.fst ⁻¹' E=E×ˢ (univ : Set Δ) from by ext z; simp]
  have h := Measure.setLIntegral_compProd (μ := a) (κ := K)
    (f := fun z : Δ×Δ =>posteriorCoordWeight i z.2)
    ((posteriorCoordWeight_measurable i).comp measurable_snd) hE MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [h]
  exact lintegral_congr (fun x=>posteriorVertexSplitKernel_mean panel w hw hf x i)

theorem posteriorVertexSplitKernel_cell_martingale (a : Measure Δ) [IsProbabilityMeasure a] :
    ∀ᵐ (z : Δ×Δ) ∂(a ⊗ₘ K),z.2.val∈preservingMenuCell panel z.1 := by
  letI := posteriorVertexSplitKernel_isMarkov panel w hw hf
  exact Measure.ae_compProd_of_ae_ae (posteriorCellGraph_measurable panel)
    (ae_of_all _ (posteriorVertexSplitKernel_carries_cell panel w hw hf))

#print axioms posteriorVertexSplitKernel_formula
#print axioms posteriorVertexSplitKernel_martingale
#print axioms posteriorVertexSplitKernel_cell_martingale
end PhysicalPosteriorVertexSplit

section PrintedRefinementOrder
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "Δ" => FinitePosteriorSimplex I
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I) (π : FullFiniteDecisionPrior I)

def posteriorLawLE (a b : ProbabilityMeasure Δ) : Prop :=
  ∃ c : Kernel Δ Δ, IsMarkovKernel c ∧
    ∀ i,c ∘ₘ posteriorCanonicalRows π b i=posteriorCanonicalRows π a i

theorem posteriorLawLE_refl (a : ProbabilityMeasure Δ) : posteriorLawLE π a a :=
  ⟨Kernel.id,inferInstance,fun _=>Measure.id_comp⟩

theorem posteriorLawLE_trans {a b c : ProbabilityMeasure Δ}
    (h₁ : posteriorLawLE π a b) (h₂ : posteriorLawLE π b c) : posteriorLawLE π a c := by
  obtain ⟨s,hs,hs'⟩ := h₁
  obtain ⟨t,ht,ht'⟩ := h₂
  exact ⟨s ∘ₖ t,inferInstance,fun i=>by rw [← Measure.comp_assoc,ht',hs']⟩

theorem posteriorLawLE_iff_martingale (a b : ProbabilityMeasure Δ) :
    posteriorLawLE π a b ↔
      ∃ m : Measure (Δ×Δ),IsFiniteMeasure m ∧ IsPosteriorMartingale a b m :=
  posteriorWeightedKernel_iff_martingale π a b

theorem posteriorLawLE_antisymm {a b : ProbabilityMeasure Δ}
    (hab : posteriorLawLE π a b) (hba : posteriorLawLE π b a) : a=b := by
  obtain ⟨m,hm,hM⟩ := (posteriorLawLE_iff_martingale π a b).mp hab
  obtain ⟨n,hn,hN⟩ := (posteriorLawLE_iff_martingale π b a).mp hba
  apply Subtype.ext
  change (a : Measure Δ)=(b : Measure Δ)
  exact opposite_posterior_martingales_same_law hM hN

def posteriorDecisionScore (menu : FinitePosteriorMenu I) (a : ProbabilityMeasure Δ) : ℝ :=
  ∫ x,posteriorMenuValue menu x ∂(a:Measure Δ)

def preservesPosteriorMenus (a b : ProbabilityMeasure Δ) : Prop :=
  posteriorLawLE π a b ∧ ∀ j,posteriorDecisionScore (panel j) a=posteriorDecisionScore (panel j) b

theorem preservesPosteriorMenus_iff_supported_martingale (a b : ProbabilityMeasure Δ) :
    preservesPosteriorMenus panel π a b ↔
      ∃ m : Measure (Δ×Δ),IsFiniteMeasure m ∧ IsPosteriorMartingale a b m ∧
        ∀ᵐ z ∂m,z.2.val∈preservingMenuCell panel z.1 := by
  constructor
  · rintro ⟨h,hMenu⟩
    obtain ⟨m,hm,hM⟩ := (posteriorLawLE_iff_martingale π a b).mp h
    exact ⟨m,hm,hM,(posterior_preserves_tests_iff_cell hM panel).mp hMenu⟩
  · rintro ⟨m,hm,hM,hC⟩
    exact ⟨(posteriorLawLE_iff_martingale π a b).mpr ⟨m,hm,hM⟩,
      (posterior_preserves_tests_iff_cell hM panel).mpr hC⟩

theorem preservesPosteriorMenus_trans {a b c : ProbabilityMeasure Δ}
    (hab : preservesPosteriorMenus panel π a b) (hbc : preservesPosteriorMenus panel π b c) :
    preservesPosteriorMenus panel π a c :=
  ⟨posteriorLawLE_trans π hab.1 hbc.1,fun j=>(hab.2 j).trans (hbc.2 j)⟩

def posteriorLawVertexSupported (a : ProbabilityMeasure Δ) : Prop :=
  ∀ᵐ x ∂(a:Measure Δ),x.val∈posteriorVertexSet panel

theorem posteriorLawVertexSupported_rigid {a b : ProbabilityMeasure Δ}
    (ha : posteriorLawVertexSupported panel a) (h : preservesPosteriorMenus panel π a b) :
    a=b := by
  obtain ⟨m,hm,hM,hC⟩ := (preservesPosteriorMenus_iff_supported_martingale panel π a b).mp h
  have hmV : ∀ᵐ z ∂m,z.1.val∈posteriorVertexSet panel := by
    have hMeas : MeasurableSet {x : Δ | x.val∈posteriorVertexSet panel} :=
      measurable_subtype_coe (preservingMenuCell_vertices_global_finite panel).measurableSet
    apply (ae_map_iff measurable_fst.aemeasurable hMeas).mp
    rw [show m.map Prod.fst=(a:Measure Δ) from hM.1]
    exact ha
  have he : (Prod.fst : Δ×Δ→Δ)=ᵐ[m] Prod.snd := by
    filter_upwards [hmV,hC] with z hz hx
    let v : PosteriorVertex panel := ⟨z.1.val,hz⟩
    have hSingleton := posteriorVertexPoint_cell_singleton panel v
    change preservingMenuCell panel z.1={z.1.val} at hSingleton
    rw [hSingleton,mem_singleton_iff] at hx
    exact Subtype.ext hx.symm
  exact Subtype.ext (hM.1.symm.trans ((Measure.map_congr he).trans hM.2.1))

def posteriorLawFromVertexWeights (a : ProbabilityMeasure Δ)
    (w : Δ→PosteriorVertex panel→ℝ) (hw : Measurable w)
    (hf : ∀ x,w x∈posteriorBarycentricWeights panel x) : ProbabilityMeasure Δ :=
  letI := posteriorVertexSplitKernel_isMarkov panel w hw hf
  ⟨posteriorVertexSplitKernel panel w hw ∘ₘ (a:Measure Δ),inferInstance⟩

theorem posteriorLawFromVertexWeights_preserves (a : ProbabilityMeasure Δ)
    (w : Δ→PosteriorVertex panel→ℝ) (hw : Measurable w)
    (hf : ∀ x,w x∈posteriorBarycentricWeights panel x) :
    preservesPosteriorMenus panel π a (posteriorLawFromVertexWeights panel a w hw hf) := by
  let c := posteriorVertexSplitKernel panel w hw
  letI := posteriorVertexSplitKernel_isMarkov panel w hw hf
  exact (preservesPosteriorMenus_iff_supported_martingale panel π _ _).mpr
    ⟨(a:Measure Δ) ⊗ₘ c,inferInstance,posteriorVertexSplitKernel_martingale panel w hw hf a,
      posteriorVertexSplitKernel_cell_martingale panel w hw hf a⟩

theorem posteriorLawFromVertexWeights_supported (a : ProbabilityMeasure Δ)
    (w : Δ→PosteriorVertex panel→ℝ) (hw : Measurable w)
    (hf : ∀ x,w x∈posteriorBarycentricWeights panel x) :
    posteriorLawVertexSupported panel (posteriorLawFromVertexWeights panel a w hw hf) := by
  apply ae_iff.mpr
  let S := {x : Δ | x.val∈posteriorVertexSet panel}
  change (posteriorVertexSplitKernel panel w hw ∘ₘ (a:Measure Δ)) Sᶜ=0
  have hS : MeasurableSet S := measurable_subtype_coe
    (preservingMenuCell_vertices_global_finite panel).measurableSet
  rw [posteriorVertexSplitKernel_formula panel w hw a,Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro v _
  rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hS.compl]
  have hP : posteriorVertexPoint panel v∈S := v.property
  rw [Set.indicator_of_notMem (by simpa [mem_compl_iff] using hP),mul_zero]

def posteriorDecisionMaximal (a b : ProbabilityMeasure Δ) : Prop :=
  preservesPosteriorMenus panel π a b ∧
    ∀ c, preservesPosteriorMenus panel π a c → posteriorLawLE π b c → posteriorLawLE π c b

theorem posterior_every_refinement_below_vertex (a b : ProbabilityMeasure Δ)
    (h : preservesPosteriorMenus panel π a b) :
    ∃ c, preservesPosteriorMenus panel π a c ∧ posteriorLawLE π b c ∧ posteriorLawVertexSupported panel c := by
  obtain ⟨w,hw,hf⟩ := posteriorBarycentricWeights_measurable_max panel (fun _=>0)
  let c := posteriorLawFromVertexWeights panel b w hw (fun x=>(hf x).1)
  have hbc : preservesPosteriorMenus panel π b c :=
    posteriorLawFromVertexWeights_preserves panel π b w hw _
  exact ⟨c,preservesPosteriorMenus_trans panel π h hbc,hbc.1,
    posteriorLawFromVertexWeights_supported panel b w hw _⟩

theorem posterior_decision_maximal_iff_vertex (a b : ProbabilityMeasure Δ)
    (h : preservesPosteriorMenus panel π a b) :
    posteriorDecisionMaximal panel π a b ↔ posteriorLawVertexSupported panel b := by
  constructor
  · intro hc
    obtain ⟨c,hc₁,hbc,hc₂⟩ := posterior_every_refinement_below_vertex panel π a b h
    have eq := posteriorLawLE_antisymm π hbc (hc.2 c hc₁ hbc)
    exact eq ▸ hc₂
  · intro hs
    refine ⟨h,fun c hc hbc => ?_⟩
    have hbMenu : ∀ j,posteriorDecisionScore (panel j) b=posteriorDecisionScore (panel j) c :=
      fun j=>(h.2 j).symm.trans (hc.2 j)
    have eq := posteriorLawVertexSupported_rigid panel π hs ⟨hbc,hbMenu⟩
    rw [eq]
    exact posteriorLawLE_refl π c

#print axioms posterior_every_refinement_below_vertex
#print axioms posterior_decision_maximal_iff_vertex
end PrintedRefinementOrder

section PrintedDisintegratedVertexFormula
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel
local instance : Nonempty Δ :=
  ⟨⟨fun _=>((Fintype.card I:ℝ)⁻¹),fun _=>inv_nonneg.mpr (Nat.cast_nonneg _),by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card I≠0)⟩⟩


theorem posteriorBarycentricWeights_measurable_fiber
    {w : Δ→V→ℝ} (hw : Measurable w) :
    MeasurableSet {x | w x∈posteriorBarycentricWeights panel x} := by
  have hEval (v : V) : Measurable (fun x=>w x v) := (measurable_pi_apply v).comp hw
  rw [show {x | w x∈posteriorBarycentricWeights panel x} =
    {x : Δ | ((∀ v,0≤w x v) ∧ ∑ v,w x v=1) ∧
      (∀ v,v∉posteriorAllowedVertices panel x→w x v=0) ∧
      (∀ i, (∑ v,w x v*v.val i)=x.val i)} from by
        ext x
        simp only [Set.mem_ofPred_eq,posteriorBarycentricWeights,finiteBarycentricFeasible,finitePosteriorSet,
          funext_iff,finiteBarycenterMap_apply]]
  rw [show {x : Δ | ((∀ v,0≤w x v) ∧ ∑ v,w x v=1) ∧
      (∀ v,v∉posteriorAllowedVertices panel x→w x v=0) ∧
      (∀ i, (∑ v,w x v*v.val i)=x.val i)} =
       (((⋂ v, {x : Δ | 0≤w x v}) ∩ {x | ∑ v,w x v=1}) ∩
        ((⋂ v, {x : Δ | v∈posteriorAllowedVertices panel x} ∪ {x | w x v=0}) ∩
          ⋂ i, {x : Δ | ∑ v,w x v*v.val i=x.val i})) from by
      ext x
      simp [imp_iff_not_or]]
  refine (MeasurableSet.inter ?_ ?_)
  · exact (MeasurableSet.iInter fun v=>measurableSet_le measurable_const (hEval v)).inter
      (measurableSet_eq_fun (Finset.measurable_sum _ fun v _=>hEval v) measurable_const)
  · refine (MeasurableSet.iInter fun v=>?_).inter (MeasurableSet.iInter fun i=>?_)
    · exact (posteriorAllowedVertices_measurable panel v).union
        (measurableSet_eq_fun (hEval v) measurable_const)
    · exact measurableSet_eq_fun
        (Finset.measurable_sum _ fun v _=>(hEval v).mul measurable_const)
        ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem posterior_finite_concentrated_measure_eq {η : Measure Δ}
    (h : ∀ᵐ y ∂η,y.val∈posteriorVertexSet panel) :
    η=∑ v : V, η {posteriorVertexPoint panel v} • Measure.dirac (posteriorVertexPoint panel v) := by
  classical
  let f : V ↪ Δ := ⟨posteriorVertexPoint panel,posteriorVertexPoint_injective panel⟩
  have hfin : ∀ᵐ y ∂η,y∈Finset.univ.map f := by
    filter_upwards [h] with y hy
    exact Finset.mem_map.mpr ⟨⟨y.val,hy⟩,Finset.mem_univ _,Subtype.ext rfl⟩
  have h' := Measure.ae_mem_finset_iff.mp hfin
  rw [Finset.sum_map] at h'
  exact h'

theorem posterior_disintegrated_vertex_weights (π : FullFiniteDecisionPrior I)
    (a b : ProbabilityMeasure Δ) (h : preservesPosteriorMenus panel π a b)
    (hv : posteriorLawVertexSupported panel b) :
    ∃ w : Δ→V→ℝ, ∃ hw : Measurable w,
      ∃ hf : ∀ x,w x∈posteriorBarycentricWeights panel x,
        b=posteriorLawFromVertexWeights panel a w hw hf := by
  classical
  obtain ⟨m,hm,hM,hC⟩ := (preservesPosteriorMenus_iff_supported_martingale panel π a b).mp h
  have hVS : MeasurableSet {y : Δ | y.val∈posteriorVertexSet panel} :=
    measurable_subtype_coe (preservingMenuCell_vertices_global_finite panel).measurableSet
  have hV : ∀ᵐ z : Δ×Δ ∂m,z.2.val∈posteriorVertexSet panel := by
    apply (ae_map_iff measurable_snd.aemeasurable hVS).mp
    rw [show m.map Prod.snd=(b:Measure Δ) from hM.2.1]
    exact hv
  have hVC : MeasurableSet {z : Δ×Δ | z.2.val∈posteriorVertexSet panel ∧
      z.2.val∈preservingMenuCell panel z.1} :=
    (measurable_snd hVS).inter (posteriorCellGraph_measurable panel)
  rw [← posteriorConditionalKernel_disintegrate hM] at hV hC
  have hVC' := (Measure.ae_compProd_iff hVC).mp (hV.and hC)
  let wt : Δ→V→ℝ := fun x v=>(m.condKernel x {posteriorVertexPoint panel v}).toReal
  have hwt : Measurable wt := Measurable.of_eval fun v=>
    (Kernel.measurable_coe _ (measurableSet_singleton (posteriorVertexPoint panel v))).ennreal_toReal
  have ht (x : Δ) (v : V) :
      ENNReal.ofReal (wt x v)=m.condKernel x {posteriorVertexPoint panel v} :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hlocal : ∀ᵐ x ∂(a : Measure Δ),
      wt x∈posteriorBarycentricWeights panel x ∧ m.condKernel x=
      ∑ v : V, ENNReal.ofReal (wt x v) • Measure.dirac (posteriorVertexPoint panel v) := by
    filter_upwards [hVC',posteriorConditionalKernel_barycenter_ENN hM] with x hx hmean
    have he : m.condKernel x=∑ v : V,ENNReal.ofReal (wt x v) • Measure.dirac (posteriorVertexPoint panel v) := by
      simp_rw [ht]
      exact posterior_finite_concentrated_measure_eq panel (η := m.condKernel x) (hx.mono fun _ h'=>h'.1)
    have hn (v : V) : 0≤wt x v := ENNReal.toReal_nonneg
    refine ⟨⟨⟨hn,?_⟩,?_,?_⟩,he⟩
    · have h' := congrArg (fun n : Measure Δ=>n univ) he
      simp only [measure_univ,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,mul_one] at h'
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _=>hn v),← ENNReal.ofReal_one] at h'
      exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun v _=>hn v) zero_le_one).mp h'.symm
    · intro v hv'
      have hnot : posteriorVertexPoint panel v ∉ {y : Δ | y.val∈preservingMenuCell panel x} := hv'
      have hnull := ae_iff.mp (hx.mono fun _ h'=>h'.2)
      have hz : m.condKernel x {posteriorVertexPoint panel v}=0 :=
        measure_mono_null (singleton_subset_iff.mpr hnot) hnull
      simp [wt,hz]
    · ext i
      rw [finiteBarycenterMap_apply]
      have h' := hmean i
      rw [he,lintegral_finsetSum_measure] at h'
      simp only [lintegral_smul_measure,smul_eq_mul,lintegral_dirac,posteriorCoordWeight] at h'
      have hvi (v : V) : 0≤v.val i := (posteriorVertexPoint panel v).property.1 i
      have hm : (∑ v : V,ENNReal.ofReal (wt x v * v.val i))=ENNReal.ofReal (x.val i) := by
        refine (Finset.sum_congr rfl fun v _=> ENNReal.ofReal_mul (hn v)).trans ?_
        exact h'
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _=>mul_nonneg (hn v) (hvi v))] at hm
      exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun v _=>mul_nonneg (hn v) (hvi v))
        (x.property.1 i)).mp hm
  obtain ⟨w₀,hw₀,hfeas⟩ := posteriorBarycentricWeights_measurable_max panel (fun _=>0)
  let S := {x | wt x∈posteriorBarycentricWeights panel x}
  have hS : MeasurableSet S := posteriorBarycentricWeights_measurable_fiber panel hwt
  let w := S.piecewise wt w₀
  have hw : Measurable w := Measurable.piecewise hS hwt hw₀
  have hf (x : Δ) : w x∈posteriorBarycentricWeights panel x := by
    by_cases hs : x∈S
    · rw [show w x=wt x from Set.piecewise_eq_of_mem S wt w₀ hs]
      exact hs
    · simpa [w,Set.piecewise_eq_of_notMem S wt w₀ hs] using (hfeas x).1
  refine ⟨w,hw,hf,Subtype.ext ?_⟩
  change (b : Measure Δ)=posteriorVertexSplitKernel panel w hw ∘ₘ (a : Measure Δ)
  have hs : m.condKernel ∘ₘ (a : Measure Δ)=(b : Measure Δ) := by
    rw [← Measure.snd_compProd,posteriorConditionalKernel_disintegrate hM,hM.2.1]
  rw [← hs]
  ext1 E hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _),Measure.bind_apply hE (Kernel.aemeasurable _)]
  apply lintegral_congr_ae
  filter_upwards [hlocal] with x hx
  have hx' : x∈S := hx.1
  have hrow : m.condKernel x=posteriorVertexSplitKernel panel w hw x := by
    exact hx.2.trans (by
      change _=∑ v : V,ENNReal.ofReal (w x v) • Measure.dirac (posteriorVertexPoint panel v)
      simp [w,Set.piecewise_eq_of_mem S wt w₀ hx'])
  rw [hrow]

theorem all_posterior_decision_maximal_laws (π : FullFiniteDecisionPrior I)
    (a b : ProbabilityMeasure Δ) :
    posteriorDecisionMaximal panel π a b ↔
      ∃ w : Δ→V→ℝ, ∃ hw : Measurable w,
        ∃ hf : ∀ x,w x∈posteriorBarycentricWeights panel x,
          b=posteriorLawFromVertexWeights panel a w hw hf := by
  constructor
  · intro hb
    exact posterior_disintegrated_vertex_weights panel π a b hb.1
      ((posterior_decision_maximal_iff_vertex panel π a b hb.1).mp hb)
  · rintro ⟨w,hw,hf,rfl⟩
    exact (posterior_decision_maximal_iff_vertex panel π a _
      (posteriorLawFromVertexWeights_preserves panel π a w hw hf)).mpr
        (posteriorLawFromVertexWeights_supported panel a w hw hf)

#print axioms all_posterior_decision_maximal_laws
end PrintedDisintegratedVertexFormula


section PosteriorSimplexFaces
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel

theorem posteriorCell_tight_rows (x : Δ) {y : I→ℝ}
    (hy : y∈preservingMenuCell panel x) :
    linearTightPattern (MENUCellRow panel x) (MENUCellBound panel) x.val ⊆
      linearTightPattern (MENUCellRow panel x) (MENUCellBound panel) y := by
  rintro ((i|(false|true))|(i|⟨j,u,v⟩)) hh
  all_goals
    change MENUCellRow panel x _ x.val=MENUCellBound panel _ at hh
    change MENUCellRow panel x _ y=MENUCellBound panel _
  · change -(x.val i)=0 at hh
    simp only [neg_eq_zero] at hh
    change -(y i)=0
    rw [hy.2.1 i hh,neg_zero]
  · simp [MENUCellBound,MENUCellRow,posteriorDot_apply,hy.1.2]
  · simp [MENUCellBound,MENUCellRow,posteriorDot_apply,hy.1.2]
  · by_cases h : x.val i=0
    · simp [MENUCellBound,MENUCellRow,h,hy.2.1 i h]
    · simp [MENUCellBound,MENUCellRow,h]
  · by_cases hu : posteriorActionOptimal panel x.val j u
    · have he : posteriorDot ((panel j).payoff v) x.val=
        posteriorDot ((panel j).payoff u) x.val := by
        simpa [MENUCellBound,MENUCellRow,hu,posteriorDot_sub,sub_eq_zero] using hh
      have hv : posteriorActionOptimal panel x.val j v :=
        fun w => (hu w).trans_eq he.symm
      have he' := le_antisymm (hy.2.2 j u hu v) (hy.2.2 j v hv u)
      simp [MENUCellBound,MENUCellRow,hu,posteriorDot_sub,he']
    · simp [MENUCellBound,MENUCellRow,hu]

theorem posteriorCell_extrapolate (x : Δ) {y : I→ℝ} (hy : y∈preservingMenuCell panel x) :
    ∃ t : ℝ, 0<t ∧ x.val+t • (x.val-y)∈preservingMenuCell panel x := by
  let a := MENUCellRow panel x
  let b := MENUCellBound panel
  let p (t : ℝ) : I→ℝ := x.val+t • (x.val-y)
  have hx : x.val∈finiteLinearCell a b := (preservingMenuCell_as_finite panel x) ▸
    self_mem_preservingMenuCell panel x
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ),∀ j,a j (p t)≤b j := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : a j x.val=b j
    · have hh : a j y=b j := posteriorCell_tight_rows panel x hy h
      exact Filter.Eventually.of_forall fun t=>by simp [p,map_smul,smul_eq_mul,h,hh]
    · have hxj : a j x.val<b j := lt_of_le_of_ne (hx j) h
      have cp : Continuous (fun t=>a j (p t)) :=
        (a j).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hp : {t : ℝ | a j (p t)<b j}∈𝓝 0 :=
        (isOpen_Iio.preimage cp).mem_nhds (by simpa [p] using hxj)
      exact (show ∀ᶠ t in 𝓝 (0:ℝ),a j (p t)<b j from hp).mono fun _ ht=>ht.le
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and hr).exists
  exact ⟨t,hs,(preservingMenuCell_as_finite panel x).symm ▸ ht⟩

theorem posteriorBarycentricWeights_for_cell_point (x : Δ) {y : I→ℝ}
    (hy : y∈preservingMenuCell panel x) :
    (finiteBarycentricFeasible (fun v : V=>v.val) (posteriorAllowedVertices panel x) y).Nonempty := by
  classical
  let U : Set (I→ℝ) := (preservingMenuCell panel x).extremePoints ℝ
  let F := (preservingMenuCell_vertices_finite panel x).toFinset
  have hF : (F:Set (I→ℝ))=U := Set.Finite.coe_toFinset _
  have hx : y∈convexHull ℝ (F:Set (I→ℝ)) := by
    rw [hF,preservingMenuCell_convexHull_vertices panel x]
    exact hy
  obtain ⟨w,h0,h1,hmean⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hx
  let prefer (v : PosteriorVertex panel) := if v∈posteriorAllowedVertices panel x then w v.val else 0
  let A := Finset.univ.filter (fun v : PosteriorVertex panel=>v∈posteriorAllowedVertices panel x)
  have hImage : A.image Subtype.val=F := by
    ext y
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      have hv' := (Finset.mem_filter.mp hv).2
      exact (preservingMenuCell_vertices_finite panel x).mem_toFinset.mpr
        ((posteriorAllowedVertices_eq_literal panel x v).mp hv')
    · intro h
      have h' := (preservingMenuCell_vertices_finite panel x).mem_toFinset.mp h
      let v : PosteriorVertex panel := ⟨y,mem_iUnion.mpr ⟨x,h'⟩⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(posteriorAllowedVertices_eq_literal panel x v).mpr h'⟩,rfl⟩
  have hSum (f : (I→ℝ)→ℝ) :
      ∑ v∈A,f v.val=∑ y∈F,f y := by
    rw [← hImage]
    exact (Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)).symm
  refine ⟨prefer,⟨⟨fun v=>?_ ,?_⟩,fun v hv=>ite_eq_right hv,?_⟩⟩
  · by_cases hv : v∈posteriorAllowedVertices panel x
    · simpa [prefer,hv] using h0 v.val
        ((preservingMenuCell_vertices_finite panel x).mem_toFinset.mpr
          ((posteriorAllowedVertices_eq_literal panel x v).mp hv))
    · simp [prefer,hv]
  · unfold prefer
    rw [← Finset.sum_filter]
    exact (hSum w).trans h1
  · funext i
    rw [finiteBarycenterMap_apply]
    have hMean := congrFun hmean i
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul] at hMean
    simp only [prefer,ite_mul,zero_mul]
    rw [← Finset.sum_filter]
    exact (hSum (fun y=>w y*y i)).trans hMean

theorem posteriorCell_allPositive_weights (x : Δ) :
    ∃ w : V→ℝ, w∈posteriorBarycentricWeights panel x ∧
      ∀ v∈posteriorAllowedVertices panel x,0<w v := by
  classical
  let B := posteriorAllowedVertices panel x
  let S := Finset.univ.filter (fun v : V => v∈B)
  have hS : S.Nonempty := by
    by_contra! hn
    have he : S=∅ := hn
    obtain ⟨w,hw⟩ := posteriorBarycentricWeights_nonempty panel x
    have hz (v : V) : w v=0 := hw.2.1 _ (by
      intro hv
      have hxv : v∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
      simp [he] at hxv)
    have hh := hw.1.2
    simp [hz] at hh
  let c : ℝ := (S.card:ℝ)⁻¹
  have hc : 0<c := inv_pos.mpr (by exact_mod_cast hS.card_pos)
  let u (v : V) := if v∈B then c else 0
  have hu : ∑ v,u v=1 := by
    change ∑ v : V,(if v∈B then c else 0)=1
    rw [← Finset.sum_filter]
    change (∑ _v∈S,c)=1
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt (by exact_mod_cast hS.card_pos))
  let y : I→ℝ := finiteBarycenterMap (fun v : V=>v.val) u
  have hy : y∈preservingMenuCell panel x := by
    have hs (v : V) (hv : v∈S) : v.val∈preservingMenuCell panel x :=
      (((posteriorAllowedVertices_eq_literal panel x v).mp (Finset.mem_filter.mp hv).2).1)
    have hsum : ∑ v∈S,c=1 := by
      simpa only [u,← Finset.sum_filter,S] using hu
    have hp := (preservingMenuCell_convex panel x).sum_mem
      (w := fun _ : V=>c) (z := fun v : V=>v.val) (fun _ _=>hc.le) hsum hs
    have he : y = ∑ v∈S,c • v.val := by
      funext i
      rw [show y i=(finiteBarycenterMap (fun v : V=>v.val) u) i from rfl,finiteBarycenterMap_apply]
      simp only [u,ite_mul,zero_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [← Finset.sum_filter]
    exact he ▸ hp
  obtain ⟨t,ht,hz⟩ := posteriorCell_extrapolate panel x hy
  obtain ⟨z,hzn,hzs,hzm⟩ := posteriorBarycentricWeights_for_cell_point panel x hz
  let A : ℝ := t/(1+t)
  let D : ℝ := 1/(1+t)
  have hA : 0<A := div_pos ht (by linarith)
  have hD : 0<D := div_pos zero_lt_one (by linarith)
  have hAD : A+D=1 := by dsimp [A,D]; field_simp; ring
  let w := A • u+D • z
  refine ⟨w,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro v
    exact add_nonneg (mul_nonneg hA.le (by change 0≤(if v∈B then c else 0); split <;> positivity))
      (mul_nonneg hD.le (hzn.1 v))
  · change ∑ v : V,(A*u v+D*z v)=1
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hu,hzn.2,mul_one,mul_one,hAD]
  · intro v hv
    change A*u v+D*z v=0
    simp [u,show v∉B from hv,hzs v hv]
  · change finiteBarycenterMap (fun v : V=>v.val) (A • u+D • z)=x.val
    rw [map_add,map_smul,map_smul,hzm,← show y=finiteBarycenterMap (fun v : V=>v.val) u from rfl]
    funext i
    change A*y i+D*(x.val i+t*(x.val i-y i))=x.val i
    dsimp [A,D]
    field_simp
    ring
  · intro v hv
    change 0<A*u v+D*z v
    rw [show u v=c from ite_eq_left hv]
    exact add_pos_of_pos_of_nonneg (mul_pos hA hc) (mul_nonneg hD.le (hzn.1 v))

#print axioms posteriorCell_extrapolate
#print axioms posteriorCell_allPositive_weights
end PosteriorSimplexFaces

section PosteriorUniqueCells
variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Nonempty J]

theorem finiteBarycentricRecord_kernel_iff (v : J→I→ℝ) (B : Set J) (z : J→ℝ) :
    finiteBarycentricRecord v B z=0 ↔
      (∑ j,z j)=0 ∧ (∑ j,z j • v j)=0 ∧ ∀ j∉B,z j=0 := by
  classical
  have hm : finiteBarycenterMap v z=∑ j,z j • v j := by
    funext i
    simp [finiteBarycenterMap_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [finiteBarycentricRecord_apply,hm]
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, congrArg (fun y=>y.2.1) h,?_⟩
    intro j hj
    simpa only [ite_eq_right hj,Prod.snd_zero,Pi.zero_apply] using congrArg (fun y=>y.2.2 j) h
  · rintro ⟨hs,hm,hz⟩
    simp only [hs,hm]
    exact Prod.ext rfl (Prod.ext rfl (funext fun j=>by
      by_cases h : j∈B <;> simp [h,hz]))

theorem finiteBarycentricRecord_injective_iff_affineIndependent
    (v : J→I→ℝ) (B : Set J) :
    Injective (finiteBarycentricRecord v B) ↔ AffineIndependent ℝ (fun j : B=>v j.val) := by
  classical
  letI : Fintype B := Fintype.ofFinite _
  have hSub (f : J→ℝ) (hf : ∀ j∉B,f j=0) :
      (∑ j : B,f j.val)=∑ j : J,f j := by
    have h0 : (Finset.univ : Finset J).subtype (fun j=>j∈B) = Finset.univ := by ext j; simp
    rw [← h0, Finset.sum_subtype_eq_sum_filter,Finset.sum_filter_of_ne]
    intro j _ hj
    exact not_imp_comm.mp (hf j) hj
  have hSubV (z : J→ℝ) (hz : ∀ j∉B,z j=0) :
      (∑ j : B,z j.val • v j.val)=∑ j : J,z j • v j := by
    funext i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      hSub (fun j=>z j * v j i) (fun j hj=>by simp [hz j hj])
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro h w hw₁ hw₂ j
    let z (i : J) := if hi : i∈B then w ⟨i,hi⟩ else 0
    have hz (i : J) (hi : i∉B) : z i=0 := dite_eq_right hi
    have hz' (i : B) : z i.val=w i := dite_eq_left i.property
    have hs : ∑ i,z i=0 := by
      rw [← hSub z hz]
      simpa only [hz'] using hw₁
    rw [Finset.weightedVSub_eq_linear_combination _ hw₁] at hw₂
    have hm : ∑ i,z i • v i=0 := by
      rw [← hSubV z hz]
      simpa only [hz'] using hw₂
    have hzero := (finiteBarycentricRecord_kernel_iff v B z).mpr ⟨hs,hm,hz⟩
    have hId : z=0 := h (hzero.trans (map_zero _).symm)
    simpa only [hz',Pi.zero_apply] using congrFun hId j.val
  · intro h u w huw
    have hzero : finiteBarycentricRecord v B (u-w)=0 := by rw [map_sub,huw,sub_self]
    obtain ⟨hs,hm,hz⟩ := (finiteBarycentricRecord_kernel_iff v B (u-w)).mp hzero
    have hs' : ∑ j : B,(u-w) j.val=0 := (hSub _ hz).trans hs
    have hm' : ∑ j : B,(u-w) j.val • v j.val=0 := (hSubV _ hz).trans hm
    have he := h (fun j=>(u-w) j.val) hs'
    rw [Finset.weightedVSub_eq_linear_combination _ hs'] at he
    funext j
    exact sub_eq_zero.mp (by
      by_cases hj : j∈B
      · exact he hm' ⟨j,hj⟩
      · exact hz j hj)

variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel

def posteriorCellIsSimplex (x : Δ) : Prop :=
  AffineIndependent ℝ (fun j : posteriorAllowedVertices panel x => j.val.val)

theorem posteriorCell_simplex_iff_unique_weights (x : Δ) :
    posteriorCellIsSimplex panel x ↔ (posteriorBarycentricWeights panel x).Subsingleton := by
  classical
  rw [posteriorCellIsSimplex,← finiteBarycentricRecord_injective_iff_affineIndependent]
  constructor
  · intro h w hw z hz
    apply h
    rw [finiteBarycentricRecord_apply,finiteBarycentricRecord_apply,hw.1.2,hz.1.2,hw.2.2,hz.2.2]
    congr 2
    funext v
    by_cases hv : v∈posteriorAllowedVertices panel x <;> simp [hv,hw.2.1,hz.2.1]
  · intro h
    obtain ⟨w,hw,hpos⟩ := posteriorCell_allPositive_weights panel x
    have hSet : posteriorBarycentricWeights panel x={w} := by
      ext z
      exact ⟨fun hz=>mem_singleton_iff.mpr (h hz hw),fun hz=>mem_singleton_iff.mp hz ▸ hw⟩
    have he : w∈(posteriorBarycentricWeights panel x).extremePoints ℝ := by simp [hSet]
    have hs : {v | w v≠0}=posteriorAllowedVertices panel x := by
      ext v
      exact ⟨fun hv=>by
        by_contra hn
        exact hv (hw.2.1 v hn),fun hv=>ne_of_gt (hpos v hv)⟩
    rw [← hs]
    exact finiteBarycentricRecord_vertex_injective _ _ _ he

theorem posteriorCell_simplex_measurable :
    MeasurableSet {x | posteriorCellIsSimplex panel x} := by
  classical
  have h (B : Set V) : MeasurableSet {x : Δ | posteriorAllowedVertices panel x=B} := by
    rw [show {x : Δ | posteriorAllowedVertices panel x=B} =
        ⋂ v : V, (if v∈B then {x : Δ | v∈posteriorAllowedVertices panel x} else
          {x : Δ | v∈posteriorAllowedVertices panel x}ᶜ) from by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.ext_iff]
      constructor
      · intro hh v
        by_cases hv : v∈B <;> simp [hv,hh v]
      · intro hh v
        have hf := hh v
        by_cases hv : v∈B <;> simpa [hv] using hf]
    exact MeasurableSet.iInter fun v=>by
      split
      · exact posteriorAllowedVertices_measurable panel v
      · exact (posteriorAllowedVertices_measurable panel v).compl
  rw [show {x | posteriorCellIsSimplex panel x} =
    ⋃ B : Set V, if AffineIndependent ℝ (fun v : B=>v.val.val) then
      {x : Δ | posteriorAllowedVertices panel x=B} else ∅ from by
    ext x
    constructor
    · intro hx
      refine mem_iUnion.mpr ⟨posteriorAllowedVertices panel x,?_⟩
      exact (ite_eq_left hx).symm ▸ rfl
    · intro hx
      obtain ⟨B,hB⟩ := mem_iUnion.mp hx
      by_cases h' : AffineIndependent ℝ (fun v : B=>v.val.val)
      · have he : posteriorAllowedVertices panel x=B := by simpa [h'] using hB
        change AffineIndependent ℝ (fun v : posteriorAllowedVertices panel x=>v.val.val)
        rw [he]
        exact h'
      · simp [h'] at hB]
  exact MeasurableSet.iUnion fun B=>by
    split
    · exact h B
    · exact MeasurableSet.empty

#print axioms posteriorCell_simplex_iff_unique_weights
#print axioms posteriorCell_simplex_measurable
end PosteriorUniqueCells

section PosteriorGreatest
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I) (π : FullFiniteDecisionPrior I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel

def posteriorDecisionGreatest (a b : ProbabilityMeasure Δ) : Prop :=
  preservesPosteriorMenus panel π a b ∧
    ∀ c,preservesPosteriorMenus panel π a c→posteriorLawLE π c b

theorem posteriorGreatest_is_maximal {a b : ProbabilityMeasure Δ}
    (h : posteriorDecisionGreatest panel π a b) : posteriorDecisionMaximal panel π a b :=
  ⟨h.1,fun c hc _=>h.2 c hc⟩

theorem posteriorWeight_le_one {x : Δ} {w : V→ℝ}
    (hw : w∈posteriorBarycentricWeights panel x) (v : V) : w v≤1 := by
  rw [← hw.1.2]
  exact Finset.single_le_sum (fun j _=>hw.1.1 j) (Finset.mem_univ v)

theorem posteriorWeight_integrable (a : Measure Δ) [IsFiniteMeasure a]
    {w : Δ→V→ℝ} (hw : Measurable w)
    (hf : ∀ x,w x∈posteriorBarycentricWeights panel x) (v : V) :
    Integrable (fun x=>w x v) a :=
  posterior_bound_integrable ((measurable_pi_apply v).comp hw)
    (fun x=>(hf x).1.1 v) (fun x=>posteriorWeight_le_one panel (hf x) v)

theorem posteriorVertexWeight_lintegral_eq_integral (a : Measure Δ) [IsFiniteMeasure a]
    {w : Δ→V→ℝ} (hw : Measurable w)
    (hf : ∀ x,w x∈posteriorBarycentricWeights panel x) (v : V) :
    (∫⁻ x,ENNReal.ofReal (w x v) ∂a).toReal=∫ x,w x v ∂a :=
  (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x=>(hf x).1.1 v))
    (posteriorWeight_integrable panel a hw hf v).aestronglyMeasurable).symm

theorem posteriorLawFromVertexWeights_atom (a : ProbabilityMeasure Δ)
    (w : Δ→V→ℝ) (hw : Measurable w)
    (hf : ∀ x,w x∈posteriorBarycentricWeights panel x) (v : V) :
    ((posteriorLawFromVertexWeights panel a w hw hf : Measure Δ) {posteriorVertexPoint panel v}).toReal =
      ∫ x,w x v ∂(a:Measure Δ) := by
  classical
  change ((posteriorVertexSplitKernel panel w hw ∘ₘ (a:Measure Δ))
    {posteriorVertexPoint panel v}).toReal=_
  rw [posteriorVertexSplitKernel_formula,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · rw [Measure.dirac_apply_of_mem (mem_singleton _),mul_one]
    exact posteriorVertexWeight_lintegral_eq_integral panel a hw hf v
  · intro j _ hj
    rw [Measure.dirac_apply' _ (measurableSet_singleton (posteriorVertexPoint panel v)),
      Set.indicator_of_notMem (fun he=>hj (posteriorVertexPoint_injective panel (mem_singleton_iff.mp he))),
      mul_zero]
  · simp

theorem posteriorLawFromVertexWeights_congr_ae (a : ProbabilityMeasure Δ)
    (w z : Δ→V→ℝ) (hw : Measurable w) (hz : Measurable z)
    (hf : ∀ x,w x∈posteriorBarycentricWeights panel x)
    (hg : ∀ x,z x∈posteriorBarycentricWeights panel x)
    (he : w=ᵐ[(a:Measure Δ)]z) :
    posteriorLawFromVertexWeights panel a w hw hf=posteriorLawFromVertexWeights panel a z hz hg := by
  apply Subtype.ext
  change posteriorVertexSplitKernel panel w hw ∘ₘ (a:Measure Δ)=
    posteriorVertexSplitKernel panel z hz ∘ₘ (a:Measure Δ)
  rw [posteriorVertexSplitKernel_formula,posteriorVertexSplitKernel_formula]
  refine Finset.sum_congr rfl fun v _=>?_ 
  rw [lintegral_congr_ae (he.mono fun x hx=>congrArg (fun u : V→ℝ=>ENNReal.ofReal (u v)) hx)]

theorem posteriorLawLE_menu_monotone (menu : FinitePosteriorMenu I)
    {a b : ProbabilityMeasure Δ} (h : posteriorLawLE π a b) :
    posteriorDecisionScore menu a≤posteriorDecisionScore menu b := by
  obtain ⟨m,hm,hM⟩ := (posteriorLawLE_iff_martingale π a b).mp h
  exact posterior_value_decision_test_monotone hM menu

theorem posteriorGreatest_iff_simplex (a : ProbabilityMeasure Δ) :
    (∃ b,posteriorDecisionGreatest panel π a b) ↔
      ∀ᵐ x ∂(a : Measure Δ),posteriorCellIsSimplex panel x := by
  classical
  constructor
  · rintro ⟨b,hb⟩
    have hMaxEq (c : ProbabilityMeasure Δ) (hc : posteriorDecisionMaximal panel π a c) : c=b :=
      posteriorLawLE_antisymm π (hb.2 c hc.1) (hc.2 b hb.1 (hb.2 c hc.1))
    have hCoord (v : V) : ∀ᵐ x ∂(a : Measure Δ), ∀ u∈posteriorBarycentricWeights panel x,
        ∀ z∈posteriorBarycentricWeights panel x,u v=z v := by
      let reward (j : V) : ℝ := if j=v then 1 else 0
      have hR (w : V→ℝ) : posteriorDot reward w=w v := by
        simp [posteriorDot_apply,reward,Finset.sum_ite_eq']
      have hR' (w : V→ℝ) : posteriorDot (fun j=> -reward j) w= -w v := by
        simp only [posteriorDot_apply,neg_mul,Finset.sum_neg_distrib]
        simpa only [posteriorDot_apply] using congrArg Neg.neg (hR w)
      obtain ⟨w,hw,hw'⟩ := posteriorBarycentricWeights_measurable_max panel reward
      obtain ⟨z,hz,hz'⟩ := posteriorBarycentricWeights_measurable_max panel (fun j=> -reward j)
      let W := posteriorLawFromVertexWeights panel a w hw (fun x=>(hw' x).1)
      let Z := posteriorLawFromVertexWeights panel a z hz (fun x=>(hz' x).1)
      have hW := (all_posterior_decision_maximal_laws panel π a W).mpr ⟨w,hw,fun x=>(hw' x).1,rfl⟩
      have hZ := (all_posterior_decision_maximal_laws panel π a Z).mpr ⟨z,hz,fun x=>(hz' x).1,rfl⟩
      have hEq : W=Z := (hMaxEq W hW).trans (hMaxEq Z hZ).symm
      have hI : (∫ x,w x v ∂(a:Measure Δ))=(∫ x,z x v ∂(a:Measure Δ)) := by
        rw [← posteriorLawFromVertexWeights_atom panel a w hw (fun x=>(hw' x).1) v,
          ← posteriorLawFromVertexWeights_atom panel a z hz (fun x=>(hz' x).1) v]
        exact congrArg (fun c : ProbabilityMeasure Δ=>
          ((c:Measure Δ) {posteriorVertexPoint panel v}).toReal) hEq
      have hUpper (x : Δ) (u : V→ℝ) (hu : u∈posteriorBarycentricWeights panel x) :
          u v≤w x v := by
        have h := (hw' x).2 hu
        change posteriorDot reward u≤posteriorDot reward (w x) at h
        simpa only [hR] using h
      have hLower (x : Δ) (u : V→ℝ) (hu : u∈posteriorBarycentricWeights panel x) :
          z x v≤u v := by
        have h := (hz' x).2 hu
        change posteriorDot (fun j=> -reward j) u≤posteriorDot (fun j=> -reward j) (z x) at h
        simpa only [hR',neg_le_neg_iff] using h
      have hGap : ∀ᵐ x ∂(a:Measure Δ),w x v=z x v := by
        have hwi := posteriorWeight_integrable panel (a:Measure Δ) hw (fun x=>(hw' x).1) v
        have hzi := posteriorWeight_integrable panel (a:Measure Δ) hz (fun x=>(hz' x).1) v
        have hn : ∀ᵐ x ∂(a:Measure Δ),0≤w x v-z x v :=
          ae_of_all _ fun x=>sub_nonneg.mpr (hUpper x _ (hz' x).1)
        have hzero : (∫ x,w x v-z x v ∂(a:Measure Δ))=0 := by
          rw [integral_sub hwi hzi,hI,sub_self]
        have hA := (integral_eq_zero_iff_of_nonneg_ae hn (hwi.sub hzi)).mp hzero
        exact hA.mono fun x hx=>sub_eq_zero.mp hx
      filter_upwards [hGap] with x hx u hu t ht
      exact le_antisymm
        ((hUpper x u hu).trans (hx.symm ▸ hLower x t ht))
        ((hUpper x t ht).trans (hx.symm ▸ hLower x u hu))
    filter_upwards [ae_all_iff.mpr hCoord] with x hx
    apply (posteriorCell_simplex_iff_unique_weights panel x).mpr
    intro w hw z hz
    exact funext fun j=>hx j w hw z hz
  · intro hSimplex
    obtain ⟨w,hw,hf⟩ := posteriorBarycentricWeights_measurable_max panel (fun _=>0)
    let b := posteriorLawFromVertexWeights panel a w hw (fun x=>(hf x).1)
    refine ⟨b,posteriorLawFromVertexWeights_preserves panel π a w hw _,fun d hd=>?_⟩
    obtain ⟨c,hc,hDC,hCV⟩ := posterior_every_refinement_below_vertex panel π a d hd
    obtain ⟨z,hz,hf',hEq⟩ := posterior_disintegrated_vertex_weights panel π a c hc hCV
    have hAe : w=ᵐ[(a:Measure Δ)]z := hSimplex.mono fun x hx=>
      (posteriorCell_simplex_iff_unique_weights panel x).mp hx (hf x).1 (hf' x)
    have hbc : b=c := (posteriorLawFromVertexWeights_congr_ae panel a w z hw hz _ _ hAe).trans hEq.symm
    exact hbc.symm ▸ hDC

theorem posteriorGreatest_full_interval {a b : ProbabilityMeasure Δ}
    (hb : posteriorDecisionGreatest panel π a b) (c : ProbabilityMeasure Δ) :
    preservesPosteriorMenus panel π a c ↔ posteriorLawLE π a c ∧ posteriorLawLE π c b := by
  constructor
  · intro h
    exact ⟨h.1,hb.2 c h⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨h₁,fun j=>le_antisymm
      (posteriorLawLE_menu_monotone π _ h₁) ((posteriorLawLE_menu_monotone π _ h₂).trans_eq (hb.1.2 j).symm)⟩

#print axioms posteriorGreatest_iff_simplex
#print axioms posteriorGreatest_full_interval
end PosteriorGreatest

section PosteriorNewMenuInterval
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I) (π : FullFiniteDecisionPrior I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel

theorem posteriorLawFromVertexWeights_score (a : ProbabilityMeasure Δ)
    (w : Δ→V→ℝ) (hw : Measurable w)
    (hf : ∀ x,w x∈posteriorBarycentricWeights panel x) (g : FinitePosteriorMenu I) :
    posteriorDecisionScore g (posteriorLawFromVertexWeights panel a w hw hf)=
      ∫ x,posteriorDot (fun v=>posteriorMenuValue g (posteriorVertexPoint panel v)) (w x) ∂(a:Measure Δ) := by
  unfold posteriorDecisionScore
  change (∫ x,posteriorMenuValue g x ∂(posteriorVertexSplitKernel panel w hw ∘ₘ (a:Measure Δ)))=_
  rw [posteriorVertexSplitKernel_formula, integral_finsetSum_measure]
  · simp only [integral_smul_measure,smul_eq_mul,integral_dirac,posteriorDot_apply]
    simp_rw [posteriorVertexWeight_lintegral_eq_integral panel (a:Measure Δ) hw hf]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun v _=>
        by
          rw [integral_const_mul,mul_comm]
    · intro v _
      exact (posteriorWeight_integrable panel (a:Measure Δ) hw hf v).const_mul _
  · intro v _
    exact (integrable_dirac (by simp)).smul_measure (by
      apply ne_of_lt (lt_of_le_of_lt (b := ∫⁻ _ : Δ,1 ∂(a:Measure Δ)) ?_ (by simp))
      exact lintegral_mono fun x=>by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (posteriorWeight_le_one panel (hf x) v))

noncomputable def posteriorCellMenuMaximum (g : FinitePosteriorMenu I) (x : Δ) : ℝ :=
  sSup ((posteriorDot (fun v : V=>posteriorMenuValue g (posteriorVertexPoint panel v))) ''
    posteriorBarycentricWeights panel x)

theorem posteriorCellMenuMaximum_select (g : FinitePosteriorMenu I) :
    ∃ w : Δ→V→ℝ, Measurable w ∧ ∀ x,w x∈posteriorBarycentricWeights panel x ∧
      posteriorCellMenuMaximum panel g x=
        posteriorDot (fun v=>posteriorMenuValue g (posteriorVertexPoint panel v)) (w x) := by
  obtain ⟨w,hw,hMax⟩ := posteriorBarycentricWeights_measurable_max panel
    (fun v=>posteriorMenuValue g (posteriorVertexPoint panel v))
  refine ⟨w,hw,fun x=>⟨(hMax x).1,?_⟩⟩
  exact (IsGreatest.csSup_eq ⟨mem_image_of_mem _ (hMax x).1,fun t ht=>by
    obtain ⟨z,hz,rfl⟩ := ht
    exact (hMax x).2 hz⟩)

theorem posteriorVertexReward_integrable (a : ProbabilityMeasure Δ) (g : FinitePosteriorMenu I)
    {w : Δ→V→ℝ} (hw : Measurable w)
    (hf : ∀ x,w x∈posteriorBarycentricWeights panel x) :
    Integrable (fun x=>posteriorDot (fun v=>posteriorMenuValue g (posteriorVertexPoint panel v))
      (w x)) (a:Measure Δ) := by
  simp only [posteriorDot_apply]
  exact integrable_finsetSum _ fun v _=>
    (posteriorWeight_integrable panel (a:Measure Δ) hw hf v).const_mul _

theorem posterior_latest_menu_maximum (a : ProbabilityMeasure Δ) (g : FinitePosteriorMenu I) :
    IsGreatest {b : ℝ | ∃ c,preservesPosteriorMenus panel π a c∧posteriorDecisionScore g c=b}
      (∫ x,posteriorCellMenuMaximum panel g x ∂(a:Measure Δ)) := by
  obtain ⟨w,hw,hf⟩ := posteriorCellMenuMaximum_select panel g
  let b := posteriorLawFromVertexWeights panel a w hw (fun x=>(hf x).1)
  have hb := posteriorLawFromVertexWeights_preserves panel π a w hw (fun x=>(hf x).1)
  have hwf := posteriorLawFromVertexWeights_score panel a w hw (fun x=>(hf x).1) g
  have hW : (∫ x,posteriorCellMenuMaximum panel g x ∂(a:Measure Δ))=posteriorDecisionScore g b :=
    (integral_congr_ae (ae_of_all _ fun x=>(hf x).2)).trans hwf.symm
  refine ⟨⟨b,hb,hW.symm⟩,?_⟩
  rintro t ⟨c,hc,rfl⟩
  obtain ⟨d,hd,hCD,hDV⟩ := posterior_every_refinement_below_vertex panel π a c hc
  obtain ⟨z,hz,hZ,hEq⟩ := posterior_disintegrated_vertex_weights panel π a d hd hDV
  apply (posteriorLawLE_menu_monotone π g hCD).trans
  rw [hEq,posteriorLawFromVertexWeights_score,hW,hwf]
  exact integral_mono
    (posteriorVertexReward_integrable panel a g hz hZ)
    (posteriorVertexReward_integrable panel a g hw (fun x=>(hf x).1))
    (fun x=>by
      rw [← (hf x).2]
      exact le_csSup (((finiteBarycentricFeasible_compact _ _ _).image
        (posteriorDot (fun v : V=>posteriorMenuValue g (posteriorVertexPoint panel v))).continuous).bddAbove)
        (mem_image_of_mem _ (hZ x)))

theorem posterior_latest_menu_minimum (a : ProbabilityMeasure Δ) (g : FinitePosteriorMenu I) :
    IsLeast {b : ℝ | ∃ c,preservesPosteriorMenus panel π a c∧posteriorDecisionScore g c=b}
      (posteriorDecisionScore g a) := by
  refine ⟨⟨a,⟨posteriorLawLE_refl π a,fun _=>rfl⟩,rfl⟩,?_⟩
  rintro t ⟨c,hc,rfl⟩
  exact posteriorLawLE_menu_monotone π g hc.1

#print axioms posterior_latest_menu_maximum
#print axioms posterior_latest_menu_minimum
end PosteriorNewMenuInterval

section PosteriorObservedCoin
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I) (π : FullFiniteDecisionPrior I)
local notation "Δ" => FinitePosteriorSimplex I

theorem ENNReal_coin_weights (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1) :
    ENNReal.ofReal (1-t)+ENNReal.ofReal t=1 := by
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht₁) ht₀,sub_add_cancel,ENNReal.ofReal_one]

def posteriorLawCoin (a b : ProbabilityMeasure Δ) (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1) :
    ProbabilityMeasure Δ :=
  ⟨ENNReal.ofReal (1-t) • (a:Measure Δ)+ENNReal.ofReal t • (b:Measure Δ),⟨by
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      measure_univ,measure_univ,mul_one,mul_one,ENNReal_coin_weights t ht₀ ht₁]⟩⟩

theorem posteriorLawCoin_score (a b : ProbabilityMeasure Δ)
    (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1) (g : FinitePosteriorMenu I) :
    posteriorDecisionScore g (posteriorLawCoin a b t ht₀ ht₁)=
      (1-t)*posteriorDecisionScore g a+t*posteriorDecisionScore g b := by
  unfold posteriorDecisionScore
  change (∫ x,posteriorMenuValue g x ∂(ENNReal.ofReal (1-t) • (a:Measure Δ)+ENNReal.ofReal t • (b:Measure Δ)))=_
  have ha := continuous_on_finite_posterior_integrable (a:Measure Δ) (posteriorMenuValue_continuous g)
  have hb := continuous_on_finite_posterior_integrable (b:Measure Δ) (posteriorMenuValue_continuous g)
  rw [integral_add_measure (ha.smul_measure ENNReal.ofReal_ne_top) (hb.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁),
    ENNReal.toReal_ofReal ht₀,smul_eq_mul,smul_eq_mul]

theorem posteriorLawCoin_below (a b c : ProbabilityMeasure Δ)
    (h₁ : posteriorLawLE π a b) (h₂ : posteriorLawLE π a c)
    (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1) :
    posteriorLawLE π a (posteriorLawCoin b c t ht₀ ht₁) := by
  obtain ⟨m,hm,hM⟩ := (posteriorLawLE_iff_martingale π a b).mp h₁
  obtain ⟨n,hn,hN⟩ := (posteriorLawLE_iff_martingale π a c).mp h₂
  let R := ENNReal.ofReal (1-t)
  let S := ENNReal.ofReal t
  let _ : IsFiniteMeasure (R • m) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top m _)⟩
  let _ : IsFiniteMeasure (S • n) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top n _)⟩
  have hsum : R+S=1 := ENNReal_coin_weights t ht₀ ht₁
  have hBlend (η : Measure Δ) : R • η+S • η=η := by rw [← add_smul,hsum,one_smul]
  refine (posteriorLawLE_iff_martingale π _ _).mpr ⟨R • m+S • n,inferInstance,?_,?_,fun i=>?_⟩
  · simp only [Measure.fst,Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable]
    rw [show m.map Prod.fst=(a:Measure Δ) from hM.1,show n.map Prod.fst=(a:Measure Δ) from hN.1,hBlend]
  · simp only [Measure.snd,Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable]
    rw [show m.map Prod.snd=(b:Measure Δ) from hM.2.1,show n.map Prod.snd=(c:Measure Δ) from hN.2.1]
    rfl
  · rw [withDensity_add_measure,withDensity_smul_measure,withDensity_smul_measure]
    simp only [Measure.fst,Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable]
    rw [show (m.withDensity (fun z : Δ×Δ=>posteriorCoordWeight i z.2)).map Prod.fst=
      (a:Measure Δ).withDensity (posteriorCoordWeight i) from hM.2.2 i,
      show (n.withDensity (fun z : Δ×Δ=>posteriorCoordWeight i z.2)).map Prod.fst=
      (a:Measure Δ).withDensity (posteriorCoordWeight i) from hN.2.2 i,hBlend]

theorem posteriorLawCoin_preserves (a b c : ProbabilityMeasure Δ)
    (h₁ : preservesPosteriorMenus panel π a b) (h₂ : preservesPosteriorMenus panel π a c)
    (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1) :
    preservesPosteriorMenus panel π a (posteriorLawCoin b c t ht₀ ht₁) := by
  refine ⟨posteriorLawCoin_below π a b c h₁.1 h₂.1 t ht₀ ht₁,fun j=>?_⟩
  rw [posteriorLawCoin_score,← h₁.2 j,← h₂.2 j]
  ring

theorem posterior_new_menu_attains_full_interval (a : ProbabilityMeasure Δ)
    (g : FinitePosteriorMenu I) :
    {b : ℝ | ∃ c,preservesPosteriorMenus panel π a c∧posteriorDecisionScore g c=b}
      =Icc (posteriorDecisionScore g a) (∫ x,posteriorCellMenuMaximum panel g x ∂(a:Measure Δ)) := by
  let L := posteriorDecisionScore g a
  let U := ∫ x,posteriorCellMenuMaximum panel g x ∂(a:Measure Δ)
  have hMax := posterior_latest_menu_maximum panel π a g
  have hMin := posterior_latest_menu_minimum panel π a g
  apply Subset.antisymm
  · intro t ht
    exact ⟨hMin.2 ht,hMax.2 ht⟩
  · intro t ht
    change L≤t ∧ t≤U at ht
    obtain ⟨b,hb,hU⟩ := hMax.1
    by_cases h : L=U
    · have ht' : t=L := le_antisymm (h.symm ▸ ht.2) ht.1
      exact ht'.symm ▸ hMin.1
    · have hPos : 0<U-L := sub_pos.mpr (lt_of_le_of_ne (ht.1.trans ht.2) h)
      let r := (t-L)/(U-L)
      have hr₀ : 0≤r := div_nonneg (sub_nonneg.mpr ht.1) hPos.le
      have hr₁ : r≤1 := (div_le_one hPos).mpr (sub_le_sub_right ht.2 L)
      refine ⟨posteriorLawCoin a b r hr₀ hr₁,
        posteriorLawCoin_preserves panel π a a b ⟨posteriorLawLE_refl π a,fun _=>rfl⟩ hb _ _ _,?_⟩
      rw [posteriorLawCoin_score,hU]
      change (1-r)*L+r*U=t
      have hr : r*(U-L)=t-L := div_mul_cancel₀ _ hPos.ne'
      nlinarith

#print axioms posteriorLawCoin_preserves
#print axioms posterior_new_menu_attains_full_interval
end PosteriorObservedCoin

section PosteriorExtraMenuSeparation
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I) (π : FullFiniteDecisionPrior I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel

def posteriorSquare (x : I→ℝ) : ℝ := ∑ i,x i * x i

theorem posteriorSq_tangent (x y : Δ) (d : ℝ) :
    posteriorDot (fun i=>2*y.val i-posteriorSquare y.val-d) x.val=
      posteriorSquare x.val-posteriorSquare (x.val-y.val)-d := by
  have h1 := x.property.2
  simp only [posteriorDot_apply,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h1,mul_one]
  unfold posteriorSquare
  simp only [Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  have h (i : I) : x.val i*y.val i=y.val i*x.val i := mul_comm _ _
  simp only [h]
  ring

theorem posteriorSquare_diff_pos {x y : I→ℝ} (h : x≠y) : 0<posteriorSquare (x-y) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,x i≠y i := not_forall.mp (fun hall=>h (funext hall))
  have hj : 0<(x i-y i)*(x i-y i) := mul_self_pos.mpr (sub_ne_zero.mpr hi)
  exact hj.trans_le (Finset.single_le_sum (fun j _=>mul_self_nonneg (x j-y j)) (Finset.mem_univ i))

theorem posterior_face_menu_atom_readout (v : V) :
    ∃ e : ℝ, 0<e ∧ ∃ g h : FinitePosteriorMenu I, ∀ j : V,
      posteriorMenuValue g (posteriorVertexPoint panel j)-
      posteriorMenuValue h (posteriorVertexPoint panel j)=(if j=v then e else 0) := by
  classical
  let dist (j : V) : ℝ := if j=v then 1 else posteriorSquare (j.val-v.val)
  have hdist (j : V) : 0<dist j := by
    by_cases hj : j=v
    · simp [dist,hj]
    · simpa [dist,hj] using posteriorSquare_diff_pos (fun h=>hj (Subtype.ext h))
  let S := (Finset.univ : Finset V).image dist
  have hS : S.Nonempty := Finset.univ_nonempty.image _
  let e := S.min' hS
  have he : 0<e := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (S.min'_mem hS)
    change 0<S.min' hS
    rw [← hj]
    exact hdist j
  have hel (j : V) : e≤dist j := S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hn : Fintype.card V-1+1=Fintype.card V := by
    have hp := Fintype.card_pos (α := V)
    omega
  let enc : Fin (Fintype.card V-1+1) ≃ V := (finCongr hn).trans (Fintype.equivFin V).symm
  let menu (d : ℝ) : FinitePosteriorMenu I :=
    ⟨Fintype.card V-1,fun u i=>2*(enc u).val i-posteriorSquare (enc u).val-(if enc u=v then d else 0)⟩
  have hValue (d : ℝ) (hd : 0≤d) (hd' : d≤e) (j : V) :
      posteriorMenuValue (menu d) (posteriorVertexPoint panel j)=
        posteriorSquare j.val-(if j=v then d else 0) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro a _ha
      let u := enc a
      rw [show (menu d).payoff a =
        (fun i=>2*u.val i-posteriorSquare u.val-(if u=v then d else 0)) from rfl]
      have ht := posteriorSq_tangent (posteriorVertexPoint panel j) (posteriorVertexPoint panel u)
        (if u=v then d else 0)
      change posteriorDot (fun i=>2*u.val i-posteriorSquare u.val-(if u=v then d else 0)) j.val =
        posteriorSquare j.val-posteriorSquare (j.val-u.val)-(if u=v then d else 0) at ht
      change (posteriorDot (fun i=>2*u.val i-posteriorSquare u.val-(if u=v then d else 0))) j.val≤_
      rw [ht]
      by_cases hju : j=u
      · rw [hju,sub_self]
        simp [posteriorSquare]
      · have hpos : 0≤posteriorSquare (j.val-u.val) :=
          Finset.sum_nonneg fun _ _=>mul_self_nonneg _
        by_cases hj : j=v
        · have hu : u≠v := fun h=>hju (hj.trans h.symm)
          have hD : d≤posteriorSquare (j.val-u.val) := by
            have ht' := hd'.trans (hel u)
            simp only [dist,ite_eq_right hu] at ht'
            have hsym : posteriorSquare (j.val-u.val)=posteriorSquare (u.val-j.val) := by
              apply Finset.sum_congr rfl
              intro i _
              change (j.val i-u.val i)*(j.val i-u.val i)=(u.val i-j.val i)*(u.val i-j.val i)
              ring
            rw [hsym,hj]
            exact ht'
          simp only [ite_eq_left hj,ite_eq_right hu]
          linarith
        · have hpen : 0≤(if u=v then d else 0) := by split <;> positivity
          rw [ite_eq_right hj]
          linarith
    · have hp := posteriorMenuValue_payoff_le (menu d) (posteriorVertexPoint panel j) (enc.symm j)
      have hPay : (menu d).payoff (enc.symm j)=
        fun i=>2*j.val i-posteriorSquare j.val-(if j=v then d else 0) := by
        change (fun i=>2*(enc (enc.symm j)).val i-posteriorSquare (enc (enc.symm j)).val-
          (if enc (enc.symm j)=v then d else 0))=_
        rw [Equiv.apply_symm_apply]
      rw [hPay] at hp
      have ht := posteriorSq_tangent (posteriorVertexPoint panel j) (posteriorVertexPoint panel j)
        (if j=v then d else 0)
      change posteriorDot (fun i=>2*j.val i-posteriorSquare j.val-(if j=v then d else 0)) j.val=
        posteriorSquare j.val-posteriorSquare (j.val-j.val)-(if j=v then d else 0) at ht
      change (posteriorDot (fun i=>2*j.val i-posteriorSquare j.val-(if j=v then d else 0))) j.val≤_ at hp
      rw [ht] at hp
      simpa [posteriorSquare] using hp
  refine ⟨e,he,menu 0,menu e,fun j=>?_⟩
  rw [hValue 0 le_rfl he.le,hValue e he.le le_rfl]
  by_cases h : j=v <;> simp [h]
#print axioms posterior_face_menu_atom_readout
end PosteriorExtraMenuSeparation

section PosteriorNonUniversalMaxima
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I) (π : FullFiniteDecisionPrior I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel

theorem posteriorVertexDistinctWitness (a : ProbabilityMeasure Δ)
    (h : ¬∀ᵐ x ∂(a:Measure Δ),posteriorCellIsSimplex panel x) :
    ∃ b c,posteriorDecisionMaximal panel π a b ∧ posteriorDecisionMaximal panel π a c ∧ b≠c := by
  have ha : preservesPosteriorMenus panel π a a := ⟨posteriorLawLE_refl π a,fun _=>rfl⟩
  obtain ⟨b,hb,_,hbs⟩ := posterior_every_refinement_below_vertex panel π a a ha
  have hbMax := (posterior_decision_maximal_iff_vertex panel π a b hb).mpr hbs
  by_contra! hAll
  have hh : posteriorDecisionGreatest panel π a b := by
    refine ⟨hb,fun c hc=>?_⟩
    obtain ⟨d,hd,hcd,hds⟩ := posterior_every_refinement_below_vertex panel π a c hc
    have hdm := (posterior_decision_maximal_iff_vertex panel π a d hd).mpr hds
    have hed := hAll b d hbMax hdm
    exact hed.symm ▸ hcd
  exact h ((posteriorGreatest_iff_simplex panel π a).mp ⟨b,hh⟩)

theorem posteriorVertex_atom_score_diff (a : ProbabilityMeasure Δ) (b : ProbabilityMeasure Δ)
    (hb : posteriorDecisionMaximal panel π a b)
    {g h : FinitePosteriorMenu I} {v : V} {e : ℝ}
    (hE : ∀ j : V,posteriorMenuValue g (posteriorVertexPoint panel j)-
      posteriorMenuValue h (posteriorVertexPoint panel j)=(if j=v then e else 0)) :
    posteriorDecisionScore g b-posteriorDecisionScore h b=
      e*((b:Measure Δ) {posteriorVertexPoint panel v}).toReal := by
  classical
  obtain ⟨w,hw,hf,rfl⟩ := (all_posterior_decision_maximal_laws panel π a b).mp hb
  rw [posteriorLawFromVertexWeights_atom,posteriorLawFromVertexWeights_score,
    posteriorLawFromVertexWeights_score,← integral_sub
    (posteriorVertexReward_integrable panel a g hw hf) (posteriorVertexReward_integrable panel a h hw hf)]
  have hPoint (x : Δ) :
      posteriorDot (fun j=>posteriorMenuValue g (posteriorVertexPoint panel j)) (w x)-
      posteriorDot (fun j=>posteriorMenuValue h (posteriorVertexPoint panel j)) (w x)=e*w x v := by
    rw [← posteriorDot_sub]
    simp only [posteriorDot_apply,hE]
    simp [Finset.sum_ite_eq']
  simp_rw [hPoint,integral_const_mul]

theorem posterior_non_simplex_some_maximal_loses_a_menu (a : ProbabilityMeasure Δ)
    (h : ¬∀ᵐ x ∂(a:Measure Δ),posteriorCellIsSimplex panel x) :
    ∃ b c g,posteriorDecisionMaximal panel π a b ∧ posteriorDecisionMaximal panel π a c ∧
      posteriorDecisionScore g b<posteriorDecisionScore g c := by
  classical
  obtain ⟨b,c,hb,hc,hbc⟩ := posteriorVertexDistinctWitness panel π a h
  have hBS := (posterior_decision_maximal_iff_vertex panel π a b hb.1).mp hb
  have hCS := (posterior_decision_maximal_iff_vertex panel π a c hc.1).mp hc
  have hAtom : ∃ v : V,((b:Measure Δ) {posteriorVertexPoint panel v}).toReal≠
      ((c:Measure Δ) {posteriorVertexPoint panel v}).toReal := by
    by_contra! hh
    apply hbc
    apply Subtype.ext
    change (b:Measure Δ)=(c:Measure Δ)
    have hb' := posterior_finite_concentrated_measure_eq panel hBS
    have hc' := posterior_finite_concentrated_measure_eq panel hCS
    apply hb'.trans (_ : _ = (c:Measure Δ))
    refine (Finset.sum_congr rfl fun v _=>?_).trans hc'.symm
    congr 1
    rw [← ENNReal.ofReal_toReal (measure_ne_top (b:Measure Δ) _),
      ← ENNReal.ofReal_toReal (measure_ne_top (c:Measure Δ) _),hh v]
  obtain ⟨v,hv⟩ := hAtom
  obtain ⟨e,he,g,g',hE⟩ := posterior_face_menu_atom_readout panel v
  have hWitness : ∃ g : FinitePosteriorMenu I,posteriorDecisionScore g b≠posteriorDecisionScore g c := by
    by_contra! hEq
    have hl := posteriorVertex_atom_score_diff panel π a b hb hE
    have hr := posteriorVertex_atom_score_diff panel π a c hc hE
    rw [hEq g,hEq g',hr] at hl
    exact hv ((mul_left_cancel₀ he.ne' hl).symm)
  obtain ⟨g,hg⟩ := hWitness
  rcases lt_or_gt_of_ne hg with hlt|hgt
  · exact ⟨b,c,g,hb,hc,hlt⟩
  · exact ⟨c,b,g,hc,hb,hgt⟩

#print axioms posterior_non_simplex_some_maximal_loses_a_menu
end PosteriorNonUniversalMaxima

section PosteriorOriginalExperiments
universe ux uy
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I) (π : FullFiniteDecisionPrior I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel

def printedOriginalPosterior {X : Type ux} [MeasurableSpace X] (P : I→Measure X)
    [∀ i,IsProbabilityMeasure (P i)] : ProbabilityMeasure Δ :=
  ⟨finitePosteriorLaw π P,inferInstance⟩

theorem posteriorLawLE_preserves_prior {a b : ProbabilityMeasure Δ}
    (h : posteriorLawLE π a b) (ha : PosteriorHasPrior π a) : PosteriorHasPrior π b := by
  obtain ⟨m,hm,hM⟩ := (posteriorLawLE_iff_martingale π a b).mp h
  intro i
  have h' := congrArg (fun η : Measure Δ=>η univ) (hM.2.2 i)
  rw [Measure.fst_apply MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.restrict_univ,ha i] at h'
  have hh := lintegral_map (posteriorCoordWeight_measurable i) measurable_snd
    (μ := m)
  rw [show m.map Prod.snd=(b:Measure Δ) from hM.2.1] at hh
  exact hh.trans h'

theorem original_posterior_preserves_iff
    {X : Type ux} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type uy} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : I→Measure X) (Q : I→Measure Y)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)] :
    preservesPosteriorMenus panel π (printedOriginalPosterior π P) (printedOriginalPosterior π Q) ↔
      (∃ κ : Kernel Y X,IsMarkovKernel κ∧∀ i,κ ∘ₘ Q i=P i) ∧
      (∀ j, (∫ x,posteriorMenuValue (panel j) x ∂finitePosteriorLaw π P)=
        ∫ y,posteriorMenuValue (panel j) y ∂finitePosteriorLaw π Q) := by
  unfold preservesPosteriorMenus
  rw [posteriorLawLE_iff_martingale,original_garbling_iff_posterior_martingale π P Q]
  rfl

theorem posteriorLawLE_realized_as_actual_refinement
    {X : Type ux} [MeasurableSpace X] [StandardBorelSpace X]
    (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]
    (b : ProbabilityMeasure Δ) (h : posteriorLawLE π (printedOriginalPosterior π P) b) :
    ∃ Q : I→Measure Δ, ∃ hQ : ∀ i,IsProbabilityMeasure (Q i),
      letI := hQ
      printedOriginalPosterior π Q=b ∧
      ∃ κ : Kernel Δ X,IsMarkovKernel κ∧∀ i,κ ∘ₘ Q i=P i := by
  have hp : PosteriorHasPrior π (printedOriginalPosterior π P) := finitePosteriorLaw_barycenter_ENN π P
  have hb : PosteriorHasPrior π b := posteriorLawLE_preserves_prior π h hp
  let Q := posteriorCanonicalRows π b
  let hQ : ∀ i,IsProbabilityMeasure (Q i) := posteriorCanonicalRows_probability π b hb
  letI := hQ
  have hExact : printedOriginalPosterior π Q=b := by
    apply Subtype.ext
    exact posteriorCanonicalRows_has_exact_law π b hb
  refine ⟨Q,hQ,hExact,?_⟩
  rw [original_garbling_iff_posterior_martingale π P Q]
  change ∃ m : Measure (Δ×Δ),IsFiniteMeasure m∧
    IsPosteriorMartingale (printedOriginalPosterior π P) (printedOriginalPosterior π Q) m
  rw [hExact]
  exact (posteriorLawLE_iff_martingale π _ _).mp h

theorem printed_actual_preserving_realization
    {X : Type ux} [MeasurableSpace X] [StandardBorelSpace X]
    (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]
    (b : ProbabilityMeasure Δ) (h : preservesPosteriorMenus panel π (printedOriginalPosterior π P) b) :
    ∃ Q : I→Measure Δ, ∃ hQ : ∀ i,IsProbabilityMeasure (Q i),
      letI := hQ
      printedOriginalPosterior π Q=b ∧
      (∃ κ : Kernel Δ X,IsMarkovKernel κ∧∀ i,κ ∘ₘ Q i=P i) ∧
      (∀ j, (∫ x,posteriorMenuValue (panel j) x ∂finitePosteriorLaw π P)=
        ∫ y,posteriorMenuValue (panel j) y ∂finitePosteriorLaw π Q) := by
  obtain ⟨Q,hQ,hb,κ,hκ,H⟩ :=
    posteriorLawLE_realized_as_actual_refinement π P b h.1
  letI := hQ
  refine ⟨Q,hQ,hb,⟨κ,hκ,H⟩,?_⟩
  exact ((original_posterior_preserves_iff panel π P Q).mp (hb.symm ▸ h)).2

#print axioms original_posterior_preserves_iff
#print axioms posteriorLawLE_realized_as_actual_refinement
#print axioms printed_actual_preserving_realization
end PosteriorOriginalExperiments

section LiteralPosteriorVertexHome
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I) (π : FullFiniteDecisionPrior I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel

def posteriorCellActualVertexEquiv (x : Δ) :
    posteriorAllowedVertices panel x ≃ (preservingMenuCell panel x).extremePoints ℝ where
  toFun v := ⟨v.val.val,(posteriorAllowedVertices_eq_literal panel x v.val).mp v.property⟩
  invFun u := ⟨⟨u.val,mem_iUnion.mpr ⟨x,u.property⟩⟩,
    (posteriorAllowedVertices_eq_literal panel x _).mpr u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem posteriorCell_simplex_is_actual_vertices (x : Δ) :
    posteriorCellIsSimplex panel x ↔
      AffineIndependent ℝ (Subtype.val : (preservingMenuCell panel x).extremePoints ℝ → I→ℝ) := by
  change AffineIndependent ℝ ((Subtype.val : _ → I→ℝ) ∘ posteriorCellActualVertexEquiv panel x) ↔ _
  exact affineIndependent_equiv (posteriorCellActualVertexEquiv panel x)

theorem posteriorCellMenuMaximum_isLiteral (g : FinitePosteriorMenu I) (x : Δ) :
    IsGreatest {r : ℝ | ∃ w∈posteriorBarycentricWeights panel x,
      r=∑ v∈Finset.univ.filter (fun v : V=>v∈posteriorAllowedVertices panel x),
        w v*posteriorMenuValue g (posteriorVertexPoint panel v)}
      (posteriorCellMenuMaximum panel g x) := by
  classical
  have he (w : V→ℝ) (hw : w∈posteriorBarycentricWeights panel x) :
      (∑ v∈Finset.univ.filter (fun v : V=>v∈posteriorAllowedVertices panel x),
        w v*posteriorMenuValue g (posteriorVertexPoint panel v))=
        posteriorDot (fun v=>posteriorMenuValue g (posteriorVertexPoint panel v)) w := by
    rw [posteriorDot_apply,Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _=>?_
    by_cases h : v∈posteriorAllowedVertices panel x
    · simp [h,mul_comm]
    · simp [h,hw.2.1 v h]
  obtain ⟨w,hw,hf⟩ := posteriorCellMenuMaximum_select panel g
  refine ⟨⟨w x,(hf x).1,((hf x).2).trans (he (w x) (hf x).1).symm⟩,?_⟩
  rintro r ⟨z,hz,rfl⟩
  rw [he z hz]
  exact le_csSup (((finiteBarycentricFeasible_compact _ _ _).image
    (posteriorDot (fun v : V=>posteriorMenuValue g (posteriorVertexPoint panel v))).continuous).bddAbove)
    (mem_image_of_mem _ hz)

theorem posteriorGreatest_is_unique {a b c : ProbabilityMeasure Δ}
    (hb : posteriorDecisionGreatest panel π a b) (hc : posteriorDecisionGreatest panel π a c) : b=c :=
  posteriorLawLE_antisymm π (hc.2 b hb.1) (hb.2 c hc.1)

#print axioms posteriorCell_simplex_is_actual_vertices
#print axioms posteriorCellMenuMaximum_isLiteral
#print axioms posteriorGreatest_is_unique
end LiteralPosteriorVertexHome

section PrintedVertexCriterion
universe ux
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {k : ℕ} (panel : Fin k→FinitePosteriorMenu I) (π : FullFiniteDecisionPrior I)
local notation "Δ" => FinitePosteriorSimplex I
local notation "V" => PosteriorVertex panel

/-- Chapter 12, Theorem 12.3.1 (The vertex criterion), with actual
posterior laws, literal finite menu cells, and the physical Blackwell
comparison certified by `original_posterior_preserves_iff` and
`printed_actual_preserving_realization`. -/
theorem printed_finite_decision_vertex_criterion
    {X : Type ux} [MeasurableSpace X] [StandardBorelSpace X]
    (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)] :
    let a := printedOriginalPosterior π P
    (∀ b,preservesPosteriorMenus panel π a b→
      (posteriorDecisionMaximal panel π a b ↔ posteriorLawVertexSupported panel b) ∧
      ∃ c, preservesPosteriorMenus panel π a c ∧ posteriorLawLE π b c ∧
        posteriorLawVertexSupported panel c) ∧
    (∀ b,posteriorDecisionMaximal panel π a b ↔
      ∃ w : Δ→V→ℝ, Measurable w ∧ (∀ x,w x∈posteriorBarycentricWeights panel x) ∧
        (b:Measure Δ)=∑ v : V,(∫⁻ x,ENNReal.ofReal (w x v) ∂(a:Measure Δ)) •
          Measure.dirac (posteriorVertexPoint panel v)) ∧
    (((∃ b,posteriorDecisionGreatest panel π a b) ↔
      ∀ᵐ x ∂(a:Measure Δ),posteriorCellIsSimplex panel x) ∧
      (∀ b,posteriorDecisionGreatest panel π a b→
        (∀ c,posteriorDecisionGreatest panel π a c→ b=c) ∧
        ∀ c,preservesPosteriorMenus panel π a c ↔ posteriorLawLE π a c ∧ posteriorLawLE π c b)) ∧
    (∀ g : FinitePosteriorMenu I,
      {s : ℝ | ∃ b,preservesPosteriorMenus panel π a b∧posteriorDecisionScore g b=s}=
        Icc (posteriorDecisionScore g a) (∫ x,posteriorCellMenuMaximum panel g x ∂(a:Measure Δ))) ∧
    ((¬∀ᵐ x ∂(a:Measure Δ),posteriorCellIsSimplex panel x) →
        ∃ b c g,posteriorDecisionMaximal panel π a b ∧ posteriorDecisionMaximal panel π a c ∧
          posteriorDecisionScore g b<posteriorDecisionScore g c) := by
  let a := printedOriginalPosterior π P
  refine ⟨fun b hb=>⟨posterior_decision_maximal_iff_vertex panel π a b hb,
    posterior_every_refinement_below_vertex panel π a b hb⟩,?_,
    ⟨posteriorGreatest_iff_simplex panel π a,fun _ hb=>⟨fun _ hc=>posteriorGreatest_is_unique panel π hb hc,
      posteriorGreatest_full_interval panel π hb⟩⟩,
    posterior_new_menu_attains_full_interval panel π a,
    posterior_non_simplex_some_maximal_loses_a_menu panel π a⟩
  intro b
  rw [all_posterior_decision_maximal_laws]
  constructor
  · rintro ⟨w,hw,hf,rfl⟩
    exact ⟨w,hw,hf,posteriorVertexSplitKernel_formula panel w hw a⟩
  · rintro ⟨w,hw,hf,hm⟩
    refine ⟨w,hw,hf,Subtype.ext ?_⟩
    exact hm.trans (posteriorVertexSplitKernel_formula panel w hw a).symm

#print axioms printed_finite_decision_vertex_criterion
end PrintedVertexCriterion

end
end InvariantsAndUniversality.MeasureGeometry
