module
public import RigidAffineChangeLaw
import all RigidAffineChangeLaw
public import Mathlib.Analysis.Normed.Group.Seminorm
import all MeasureGeometry
import all Solution
public section

namespace InvariantsAndUniversality.MeasureGeometry.SignedVariation
noncomputable section
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

@[expose] def value (s : SignedMeasure Ω) : ℝ := (s.totalVariation univ).toReal

theorem value_add_le (s t : SignedMeasure Ω) : value (s+t)≤value s+value t := by
  let a := s.toJordanDecomposition.posPart+t.toJordanDecomposition.posPart
  let b := s.toJordanDecomposition.negPart+t.toJordanDecomposition.negPart
  have h : s+t=a.toSignedMeasure-b.toSignedMeasure := by
    calc
      s+t = (s.toJordanDecomposition.posPart.toSignedMeasure-s.toJordanDecomposition.negPart.toSignedMeasure)+
          (t.toJordanDecomposition.posPart.toSignedMeasure-t.toJordanDecomposition.negPart.toSignedMeasure) :=
        congrArg₂ (·+·) (signed_eq_diff_parts s) (signed_eq_diff_parts t)
      _ = _ := by
        dsimp [a,b]
        rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
        abel
  have h' : (s+t).totalVariation univ ≤ (a+b) univ := by
    rw [h]
    change ((a.toSignedMeasure-b.toSignedMeasure).toJordanDecomposition.posPart +
      (a.toSignedMeasure-b.toSignedMeasure).toJordanDecomposition.negPart) univ ≤ _
    rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
    exact add_le_add (Measure.sub_le : a-b≤a) (Measure.sub_le : b-a≤b) _
  have hab : a+b = s.totalVariation+t.totalVariation := by
    change (s.toJordanDecomposition.posPart+t.toJordanDecomposition.posPart) +
      (s.toJordanDecomposition.negPart+t.toJordanDecomposition.negPart) =
      (s.toJordanDecomposition.posPart+s.toJordanDecomposition.negPart) +
      (t.toJordanDecomposition.posPart+t.toJordanDecomposition.negPart)
    ac_rfl
  rw [hab,Measure.add_apply] at h'
  unfold value
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) h'

theorem value_eq_zero {s : SignedMeasure Ω} (h : value s=0) : s=0 := by
  have h' : s.totalVariation univ=0 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp (by exact h)
  apply VectorMeasure.ext
  intro A _
  exact (s.null_of_totalVariation_zero (measure_mono_null (subset_univ _) h')).trans (zero_apply _).symm

theorem totalVariation_smul_nnreal (s : SignedMeasure Ω) (r : ℝ≥0) :
    (r • s).totalVariation = r • s.totalVariation := by
  change ((r • s).toJordanDecomposition.posPart+(r • s).toJordanDecomposition.negPart) =
    r • (s.toJordanDecomposition.posPart+s.toJordanDecomposition.negPart)
  rw [SignedMeasure.toJordanDecomposition_smul,JordanDecomposition.smul_posPart,
    JordanDecomposition.smul_negPart,← smul_add]

theorem value_smul_nnreal (s : SignedMeasure Ω) (r : ℝ≥0) :
    value (r • s) = r * value s := by
  unfold value
  rw [totalVariation_smul_nnreal,ENNReal.smul_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_toReal]

theorem value_neg (s : SignedMeasure Ω) : value (-s)=value s := by rw [value,SignedMeasure.totalVariation_neg]; rfl

theorem value_smul (r : ℝ) (s : SignedMeasure Ω) : value (r • s)=‖r‖ * value s := by
  by_cases hr : 0≤r
  · rw [Real.norm_of_nonneg hr,← Real.coe_toNNReal r hr]
    exact value_smul_nnreal _ _
  · have hr' := le_of_not_ge hr
    have h : r • s = -((-r) • s) := by
      have e := neg_smul (-r) s
      rw [neg_neg] at e
      exact e
    rw [h,value_neg,Real.norm_of_nonpos hr',← Real.coe_toNNReal (-r) (neg_nonneg.mpr hr')]
    exact value_smul_nnreal _ _

@[expose] def signedAddGroupNorm : AddGroupNorm (SignedMeasure Ω) where
  toFun := value
  map_zero' := by simp [value,SignedMeasure.totalVariation_zero]
  add_le' := value_add_le
  neg' := value_neg
  eq_zero_of_map_eq_zero' := fun _ h => value_eq_zero h

scoped instance signedNormedAddCommGroup : NormedAddCommGroup (SignedMeasure Ω) :=
  signedAddGroupNorm.toNormedAddCommGroup

scoped instance signedNormedSpace : NormedSpace ℝ (SignedMeasure Ω) :=
  NormedSpace.ofCore {
    norm_nonneg := fun _ => ENNReal.toReal_nonneg
    norm_smul := value_smul
    norm_triangle := value_add_le
    norm_eq_zero_iff := fun x => ⟨value_eq_zero,fun h => by rw [h]; exact signedAddGroupNorm.map_zero'⟩ }

theorem norm_eq_value (s : SignedMeasure Ω) : ‖s‖=value s := rfl

theorem norm_positive (u : Measure Ω) [IsFiniteMeasure u] : ‖u.toSignedMeasure‖ = (u univ).toReal := by
  rw [norm_eq_value]
  change (u.toSignedMeasure.totalVariation univ).toReal = _
  rw [← sub_zero u.toSignedMeasure,← Measure.toSignedMeasure_zero,
    SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart,Measure.sub_zero,Measure.zero_sub,add_zero]

#print axioms signedNormedSpace
end
end InvariantsAndUniversality.MeasureGeometry.SignedVariation

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal SignedVariation
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

section WeakTopology
variable {V W A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace A]

/-- The weak, not weak-star or narrow, topology of the normed vector space:
the initial topology of all continuous real linear functionals. -/
@[expose, instance_reducible] def banachWeakTopology (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    TopologicalSpace V :=
  ⨅ L : V →L[ℝ] ℝ, TopologicalSpace.induced L inferInstance

theorem continuous_banachWeak_iff {f : A→V} :
    @Continuous A V _ (banachWeakTopology V) f ↔ ∀ L : V→L[ℝ] ℝ, Continuous (L∘f) := by
  unfold banachWeakTopology
  rw [continuous_iInf_rng]
  exact forall_congr' fun _ => continuous_induced_rng

theorem continuousLinearMap_banachWeak (L : V→L[ℝ] W) :
    @Continuous V W (banachWeakTopology V) (banachWeakTopology W) L := by
  apply (@continuous_banachWeak_iff W V _ _ (banachWeakTopology V) L).mpr
  intro k
  have hh : @Continuous V ℝ (banachWeakTopology V) _ ((k.comp L)∘id) :=
    (@continuous_banachWeak_iff V V _ _ (banachWeakTopology V) id).mp
      (@continuous_id V (banachWeakTopology V)) (k.comp L)
  exact hh

theorem banachWeak_continuous_of_uniform_norm_limit {F : ℕ→A→V} {f : A→V}
    (hlim : TendstoUniformly F f atTop)
    (hcont : ∀ n, @Continuous A V _ (banachWeakTopology V) (F n)) :
    @Continuous A V _ (banachWeakTopology V) f := by
  apply continuous_banachWeak_iff.mpr
  intro L
  have hlim' : TendstoUniformly (fun n => L∘F n) (L∘f) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro e he
    obtain ⟨C,hC,hB⟩ := L.bound
    filter_upwards [(Metric.tendstoUniformly_iff.mp hlim) (e/C) (div_pos he hC)] with n hn
    intro x
    have hh := hn x
    rw [dist_eq_norm] at hh
    change dist (L (f x)) (L (F n x)) < e
    rw [dist_eq_norm,← map_sub]
    exact (hB _).trans_lt (by have ht := (lt_div_iff₀ hC).mp hh; simpa [mul_comm] using ht)
  apply hlim'.continuous
  exact (Eventually.of_forall fun n => continuous_banachWeak_iff.mp (hcont n) L).frequently
end WeakTopology

section Density
variable {Ω : Type*} [MeasurableSpace Ω]
variable (f : Ω→ℝ≥0∞) (hf : Measurable f) (k : ℝ≥0) (hk : ∀ z, f z≤(k : ℝ≥0∞))

include hf hk in
theorem bounded_withDensity_finite (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.withDensity f) := by
  apply isFiniteMeasure_of_le (k • μ)
  rw [ENNReal.smul_def,← withDensity_const]
  exact withDensity_mono (Eventually.of_forall hk)

@[expose] def boundedDensityArrow :
    PositiveBandArrow (allFinitePositive Ω) (allFinitePositive Ω) where
  map μ _ := μ.withDensity f
  finite μ _ _ := bounded_withDensity_finite f hf k hk μ
  mem μ _ _ := by
    letI := bounded_withDensity_finite f hf k hk μ
    exact allFinitePositive_generated (μ.withDensity f)
  add μ ν _ _ := withDensity_add_measure μ ν f
  smul c μ _ := by
    simpa only [ENNReal.smul_def] using (withDensity_smul_measure (μ := μ) (c : ℝ≥0∞) f)

@[expose] def boundedDensityLinear : SignedMeasure Ω →ₗ[ℝ] SignedMeasure Ω :=
  (signedGeneratedBand (allFinitePositive Ω)).subtype.comp
    ((boundedDensityArrow f hf k hk).toSignedLinear.comp (allFiniteSignedLift Ω))

theorem boundedDensityLinear_positive (μ : Measure Ω) [IsFiniteMeasure μ] :
    letI := bounded_withDensity_finite f hf k hk μ
    boundedDensityLinear f hf k hk μ.toSignedMeasure = (μ.withDensity f).toSignedMeasure :=
  (boundedDensityArrow f hf k hk).signedVal_positive μ (allFinitePositive_generated μ)

theorem boundedDensityLinear_norm (s : SignedMeasure Ω) :
    ‖boundedDensityLinear f hf k hk s‖ ≤ k * ‖s‖ := by
  let A := boundedDensityArrow f hf k hk
  have hsing (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (_ : CountablyGeneratedAC (allFinitePositive Ω) μ)
      (_ : CountablyGeneratedAC (allFinitePositive Ω) ν) (h : μ ⟂ₘ ν) :
      A.map μ ⟂ₘ A.map ν :=
    h.mono_ac (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _)
  have hJ := A.signedVal_Jordan hsing (allFiniteSignedLift Ω s)
  let u := s.toJordanDecomposition.posPart
  let v := s.toJordanDecomposition.negPart
  have hD (m : Measure Ω) : (m.withDensity f) univ≤(k : ℝ≥0∞)*m univ := by
    have hm := withDensity_mono (μ := m) (Eventually.of_forall hk)
    rw [withDensity_const] at hm
    exact hm univ
  have e : (boundedDensityLinear f hf k hk s).totalVariation univ ≤ (k : ℝ≥0∞)*s.totalVariation univ := by
    change
      ((A.signedVal (allFiniteSignedLift Ω s)).toJordanDecomposition.posPart+
        (A.signedVal (allFiniteSignedLift Ω s)).toJordanDecomposition.negPart) univ ≤
        (k : ℝ≥0∞)*(u+v) univ
    rw [hJ.1,hJ.2,Measure.add_apply,Measure.add_apply,mul_add]
    exact add_le_add (hD u) (hD v)
  rw [SignedVariation.norm_eq_value,SignedVariation.norm_eq_value]
  unfold SignedVariation.value
  rw [← ENNReal.coe_toReal,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) e

def boundedDensityContinuousLinear : SignedMeasure Ω →L[ℝ] SignedMeasure Ω :=
  (boundedDensityLinear f hf k hk).mkContinuous k (boundedDensityLinear_norm f hf k hk)

#print axioms boundedDensityContinuousLinear
end Density
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal SignedVariation Topology
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

theorem signedVariation_dist_positive_submeasure {u v : Measure Ω} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (h : u≤v) : dist v.toSignedMeasure u.toSignedMeasure = (v univ).toReal-(u univ).toReal := by
  let w := v-u
  have h₁ : w+u=v := Measure.sub_add_cancel_of_le h
  have e := finite_signed_conversion_congr h₁
  rw [Measure.toSignedMeasure_add] at e
  have e' : v.toSignedMeasure-u.toSignedMeasure=w.toSignedMeasure := by rw [← e,add_sub_cancel_right]
  rw [dist_eq_norm,e',SignedVariation.norm_positive]
  have k := congrArg (fun m : Measure Ω => m univ) h₁
  rw [Measure.add_apply] at k
  rw [← k,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),add_sub_cancel_right]

@[expose] def densityCutoff (g : Z→ℝ≥0∞) (n : ℕ) (z : Z) : ℝ≥0∞ := min (g z) n

theorem densityCutoff_measurable {g : Z→ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable (densityCutoff g n) := hg.min measurable_const

theorem densityCutoff_le (g : Z→ℝ≥0∞) (n : ℕ) (z : Z) :
    densityCutoff g n z ≤ (n : ℝ≥0∞) := min_le_right _ _

theorem densityCutoff_iSup (g : Z→ℝ≥0∞) (z : Z) : (⨆ n, densityCutoff g n z)=g z := by
  apply le_antisymm (iSup_le fun n => min_le_left _ _)
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (r := (r : ℝ≥0∞)) ENNReal.coe_ne_top
  exact (le_min hr.le hn.le).trans (le_iSup (fun n => densityCutoff g n z) n)

theorem densityCutoff_mono (g : Z→ℝ≥0∞) : Monotone (densityCutoff g) := by
  intro a b h x
  exact min_le_min_left _ (by exact_mod_cast h)

theorem densityCutoff_mass_tendsto (m : Measure Z) {g : Z→ℝ≥0∞}
    [IsFiniteMeasure (m.withDensity g)] (hg : Measurable g) :
    Tendsto (fun n : ℕ => ((m.withDensity (densityCutoff g n)) univ).toReal) atTop
      (𝓝 ((m.withDensity g) univ).toReal) := by
  have hMon : Monotone (fun n => (m.withDensity (densityCutoff g n)) univ) :=
    fun i j h => (withDensity_mono (Eventually.of_forall (densityCutoff_mono g h))) univ
  have e : (⨆ n, (m.withDensity (densityCutoff g n)) univ) = (m.withDensity g) univ := by
    simp only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [← lintegral_iSup (densityCutoff_measurable hg) (densityCutoff_mono g)]
    exact lintegral_congr_ae (Eventually.of_forall (densityCutoff_iSup g))
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (e ▸ tendsto_atTop_iSup hMon)

def densityCutoffContinuousLinear {q : Ω→Z} (hq : Measurable q) {g : Z→ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    SignedMeasure Ω →L[ℝ] SignedMeasure Ω :=
  boundedDensityContinuousLinear (densityCutoff g n ∘ q) ((densityCutoff_measurable hg n).comp hq)
    (n : ℝ≥0) (by intro z; rw [ENNReal.coe_natCast]; exact densityCutoff_le g n (q z))

theorem densityCutoff_uniform_actual_lifts {q : Ω→Z} (hq : Measurable q) {g : Z→ℝ≥0∞}
    (hg : Measurable g) {m : Measure Z} [IsFiniteMeasure (m.withDensity g)]
    (Q T : Y→Measure Ω) [∀ y, IsFiniteMeasure (Q y)] [∀ y, IsFiniteMeasure (T y)]
    (hQ : ∀ y, (Q y).map q=m) (hT : ∀ y, T y=(Q y).withDensity (g∘q)) :
    TendstoUniformly (fun n y => densityCutoffContinuousLinear hq hg n (Q y).toSignedMeasure)
      (fun y => (T y).toSignedMeasure) atTop := by
  let d (n : ℕ) := ((m.withDensity g) univ).toReal - ((m.withDensity (densityCutoff g n)) univ).toReal
  have ht : Tendsto d atTop (𝓝 0) := by
    have h₀ : Tendsto (fun _ : ℕ => ((m.withDensity g) univ).toReal) atTop
        (𝓝 ((m.withDensity g) univ).toReal) := tendsto_const_nhds
    simpa only [d,sub_self] using (h₀.sub (densityCutoff_mass_tendsto m hg))
  apply Metric.tendstoUniformly_iff.mpr
  intro e he
  filter_upwards [ht.eventually_lt tendsto_const_nhds he] with n hn
  intro y
  let K := (Q y).withDensity (densityCutoff g n ∘ q)
  letI : IsFiniteMeasure K := bounded_withDensity_finite (densityCutoff g n ∘ q)
    ((densityCutoff_measurable hg n).comp hq) (n : ℝ≥0)
    (by intro z; rw [ENNReal.coe_natCast]; exact densityCutoff_le g n (q z)) (Q y)
  have eK : densityCutoffContinuousLinear hq hg n (Q y).toSignedMeasure = K.toSignedMeasure :=
    boundedDensityLinear_positive _ _ _ _ _
  have hKT : K≤T y := by
    rw [hT]
    exact withDensity_mono (Eventually.of_forall (fun z => min_le_left _ _))
  have hK : K.map q = m.withDensity (densityCutoff g n) := by
    change ((Q y).withDensity (densityCutoff g n ∘ q)).map q=_
    rw [map_withDensity_pullback_exact hq _ (densityCutoff_measurable hg n),hQ y]
  have hT' : (T y).map q = m.withDensity g := by
    rw [hT,map_withDensity_pullback_exact hq _ hg,hQ y]
  have hv (u : Measure Ω) : (u.map q) univ=u univ := by
    rw [Measure.map_apply hq MeasurableSet.univ,preimage_univ]
  have e' : dist (T y).toSignedMeasure (densityCutoffContinuousLinear hq hg n (Q y).toSignedMeasure) = d n := by
    rw [eK,signedVariation_dist_positive_submeasure hKT,← hv (T y),← hv K,hT',hK]
  rw [e']
  exact hn

#print axioms densityCutoff_uniform_actual_lifts
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal SignedVariation Topology
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {Ω X Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable (G : I→Measure Ω) (H : Y→Measure Ω) [∀ i, IsFiniteMeasure (G i)] [∀ y, IsFiniteMeasure (H y)]
variable (hGH : ∀ i, CountablyGeneratedAC H (G i))
variable (f : Ω→ℝ≥0∞) (hf : Measurable f) (k : ℝ≥0) (hk : ∀ z, f z≤(k : ℝ≥0∞))

@[expose] def boundedCrossBandDensityArrow : PositiveBandArrow G H where
  map μ _ := μ.withDensity f
  finite μ _ _ := bounded_withDensity_finite f hf k hk μ
  mem μ _ hμ := (hμ.of_generators hGH).trans_ac (withDensity_absolutelyContinuous _ _)
  add μ ν _ _ := withDensity_add_measure μ ν f
  smul c μ _ := by
    simpa only [ENNReal.smul_def] using (withDensity_smul_measure (μ := μ) (c : ℝ≥0∞) f)

theorem boundedCrossBandDensityArrow_norm (s : signedGeneratedBand G) :
    ‖(boundedCrossBandDensityArrow G H hGH f hf k hk).toSignedLinear s‖ ≤ k * ‖s‖ := by
  let A := boundedCrossBandDensityArrow G H hGH f hf k hk
  have hsing (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (_ : CountablyGeneratedAC G μ) (_ : CountablyGeneratedAC G ν) (h : μ ⟂ₘ ν) :
      A.map μ ⟂ₘ A.map ν :=
    h.mono_ac (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _)
  have hJ := A.signedVal_Jordan hsing s
  let u := s.1.toJordanDecomposition.posPart
  let v := s.1.toJordanDecomposition.negPart
  have hD (m : Measure Ω) : (m.withDensity f) univ≤(k : ℝ≥0∞)*m univ := by
    have hm := withDensity_mono (μ := m) (Eventually.of_forall hk)
    rw [withDensity_const] at hm
    exact hm univ
  have e : (A.toSignedLinear s).1.totalVariation univ ≤ (k : ℝ≥0∞)*s.1.totalVariation univ := by
    change
      ((A.signedVal s).toJordanDecomposition.posPart+(A.signedVal s).toJordanDecomposition.negPart) univ ≤
        (k : ℝ≥0∞)*(u+v) univ
    rw [hJ.1,hJ.2,Measure.add_apply,Measure.add_apply,mul_add]
    exact add_le_add (hD u) (hD v)
  change ‖(A.toSignedLinear s).1‖ ≤ k * ‖s.1‖
  rw [SignedVariation.norm_eq_value,SignedVariation.norm_eq_value]
  unfold SignedVariation.value
  rw [← ENNReal.coe_toReal,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) e

def boundedCrossBandDensityContinuousLinear :
    signedGeneratedBand G →L[ℝ] signedGeneratedBand H :=
  (boundedCrossBandDensityArrow G H hGH f hf k hk).toSignedLinear.mkContinuous k
    (boundedCrossBandDensityArrow_norm G H hGH f hf k hk)

theorem boundedCrossBandDensity_positive (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : CountablyGeneratedAC G μ) :
    letI := bounded_withDensity_finite f hf k hk μ
    ((boundedCrossBandDensityContinuousLinear G H hGH f hf k hk)
      ⟨μ.toSignedMeasure,signed_toSignedMeasure_mem _ _ hμ⟩).1 = (μ.withDensity f).toSignedMeasure :=
  (boundedCrossBandDensityArrow G H hGH f hf k hk).signedVal_positive μ hμ

variable {S : Type*} [MeasurableSpace S] (P : Y→Measure S) [∀ y, IsFiniteMeasure (P y)]

@[expose,instance_reducible] def liftVariationTopology : TopologicalSpace Y :=
  TopologicalSpace.induced (signedPhysicalRow P) inferInstance

@[expose,instance_reducible] def liftBanachWeakTopology : TopologicalSpace Y :=
  TopologicalSpace.induced (signedPhysicalRow P) (banachWeakTopology (signedGeneratedBand P))

theorem signedLinearEquiv_normContinuous
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand H)
    (hE : ∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ) :
    ∀ z : signedGeneratedBand P, ‖E z‖≤1*‖z‖ := by
  intro z
  change SignedVariation.value (E z).1 ≤ 1 * SignedVariation.value z.1
  rw [one_mul]
  exact (congrArg ENNReal.toReal (hE z)).le

variable {q : Ω→X} (hq : Measurable q) {g : X→ℝ≥0∞} (hg : Measurable g)
variable {m : Measure X} [IsFiniteMeasure (m.withDensity g)]

include hq hg in
/-- Uniform truncation preserves the actual norm and Banach-weak
topologies on lift families, even when the inverse base density is
unbounded. The target family has no uniform global (L^\infty) assumption. -/
theorem reweightedLift_continuous_two_topologies (Q : Y→Measure Ω) [∀ y, IsFiniteMeasure (Q y)]
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand Q)
    (hE : ∀ z : signedGeneratedBand P, (E z).1.totalVariation univ=z.1.totalVariation univ)
    (hRow : ∀ y, E (signedPhysicalRow P y)=signedPhysicalRow Q y)
    (hQmap : ∀ y, (Q y).map q=m)
    (hRow' : ∀ y, H y=(Q y).withDensity (g∘q))
    (hGH : ∀ y, CountablyGeneratedAC H (Q y)) :
    @Continuous Y Y (liftVariationTopology P) (liftVariationTopology H) id ∧
      @Continuous Y Y (liftBanachWeakTopology P) (liftBanachWeakTopology H) id := by
  let L := E.toLinearMap.mkContinuous 1 (signedLinearEquiv_normContinuous Q P E hE)
  let K (n : ℕ) := boundedCrossBandDensityContinuousLinear Q H hGH (densityCutoff g n ∘ q)
    ((densityCutoff_measurable hg n).comp hq) (n : ℝ≥0)
    (by intro z; rw [ENNReal.coe_natCast]; exact densityCutoff_le g n (q z))
  let F (n : ℕ) (y : Y) := K n (L (signedPhysicalRow P y))
  have eF (n : ℕ) (y : Y) :
      (F n y).1=densityCutoffContinuousLinear hq hg n (Q y).toSignedMeasure := by
    have eL : L (signedPhysicalRow P y)=signedPhysicalRow Q y := hRow y
    have eK := boundedCrossBandDensity_positive Q H hGH (densityCutoff g n ∘ q)
      ((densityCutoff_measurable hg n).comp hq) (n : ℝ≥0)
      (by intro z; rw [ENNReal.coe_natCast]; exact densityCutoff_le g n (q z))
      (Q y) (CountablyGeneratedAC.generator Q y)
    dsimp only [F]
    rw [eL]
    exact eK.trans (boundedDensityLinear_positive _ _ _ _ _).symm
  have hlim : TendstoUniformly F (signedPhysicalRow H) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro e he
    filter_upwards [(Metric.tendstoUniformly_iff.mp
      (densityCutoff_uniform_actual_lifts hq hg Q H hQmap hRow')) e he] with n hn
    intro y
    change dist (H y).toSignedMeasure (F n y).1 < e
    rw [eF]
    exact hn y
  constructor
  · apply continuous_induced_rng.mpr
    change @Continuous Y (signedGeneratedBand H) (liftVariationTopology P) _ (signedPhysicalRow H)
    letI : TopologicalSpace Y := liftVariationTopology P
    exact hlim.continuous (Eventually.of_forall (fun n =>
      (K n).continuous.comp (L.continuous.comp continuous_induced_dom))).frequently
  · apply continuous_induced_rng.mpr
    change @Continuous Y (signedGeneratedBand H) (liftBanachWeakTopology P)
      (banachWeakTopology (signedGeneratedBand H)) (signedPhysicalRow H)
    letI : TopologicalSpace Y := liftBanachWeakTopology P
    apply banachWeak_continuous_of_uniform_norm_limit hlim
    intro n
    exact @Continuous.comp Y (signedGeneratedBand P) (signedGeneratedBand H)
      (liftBanachWeakTopology P) (banachWeakTopology (signedGeneratedBand P))
      (banachWeakTopology (signedGeneratedBand H)) _ _
      (continuousLinearMap_banachWeak ((K n).comp L)) continuous_induced_dom

#print axioms reweightedLift_continuous_two_topologies
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal SignedVariation Topology
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable [MeasurableSpace X] [MeasurableSpace Z]
variable {P : Y → Measure S} {T : Y → Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (hP : ∀ j, (P j).map p=μ) (hQ : ∀ j, (T j).map q=ν)

include hq hQ in
theorem affineLift_continuous_two_topologies [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFull) t)
    (hrow : ∀ j : Y, t (signedLiftMember P j)=signedLiftMember T j) :
    @Continuous Y Y (liftVariationTopology P) (liftVariationTopology T) id ∧
      @Continuous Y Y (liftBanachWeakTopology P) (liftBanachWeakTopology T) id := by
  obtain ⟨φ,hφ,hφu,hJ,hJb,hB,hUmap,hU,E,hE,hEi,hTV,hO,hUniq⟩ :=
    affineLift_reweighted_lattice_reconstruction hp hq hP hQ hFull hFull' hR hR₂ hR' hR'₂ t ht hrow
  let m := pushAlongEventAlgebra φ (Measure.AbsolutelyContinuous.rfl : μ≪μ)
  let J := m.rnDeriv ν
  let U := baseReweightedFamily T q J
  letI : ∀ j, IsFiniteMeasure (U j) := hU
  let g : Z→ℝ≥0∞ := fun z => (J z)⁻¹
  have hJm : Measurable J := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := hJm.inv
  have him : m.withDensity g=ν := by
    rw [← show ν.withDensity J=m from hJ]
    exact withDensity_inv_same hJm (hJb.mono fun _ e => ne_of_gt e.1) (hJb.mono fun _ e => ne_of_lt e.2)
  letI : IsFiniteMeasure (m.withDensity g) := him.symm ▸ inferInstance
  have hrow' (i : Y) : T i = (U i).withDensity (g∘q) := by
    have hh : ∀ᵐ z ∂(T i).map q, 0<J z ∧ J z<⊤ := by
      rw [hQ]; exact hJb
    have hh' := ae_of_ae_map hq.aemeasurable hh
    exact (withDensity_inv_same (μ := T i) (hJm.comp hq) (hh'.mono fun _ e => ne_of_gt e.1)
      (hh'.mono fun _ e => ne_of_lt e.2)).symm
  exact reweightedLift_continuous_two_topologies T P hq hg U E hTV
    (hE.row_subtype) hUmap hrow'
    (fun i => (CountablyGeneratedAC.generator T i).trans_ac (withDensity_absolutelyContinuous _ _))

include hq hQ in
theorem affineLift_homeomorphism_two_topologies [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (t : signedLiftSet P ≃ signedLiftSet T) (ht : IsAffineEquivOn (signedLiftSet_convex hp hP hFull) t)
    (hrow : ∀ j : Y, t (signedLiftMember P j)=signedLiftMember T j) :
    liftVariationTopology P = liftVariationTopology T ∧
      liftBanachWeakTopology P = liftBanachWeakTopology T := by
  have h₁ := affineLift_continuous_two_topologies hp hq hP hQ hFull hFull' hR hR₂ hR' hR'₂ t ht hrow
  have h₂ := affineLift_continuous_two_topologies hq hp hQ hP hFull' hFull hR' hR'₂ hR hR₂ t.symm
    (isAffineEquivOn_symm ht) (fun j => t.symm_apply_eq.mpr (hrow j).symm)
  refine ⟨le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  all_goals first
    | simpa only [continuous_iff_le_induced,induced_id] using h₁.1
    | simpa only [continuous_iff_le_induced,induced_id] using h₂.1
    | simpa only [continuous_iff_le_induced,induced_id] using h₁.2
    | simpa only [continuous_iff_le_induced,induced_id] using h₂.2

#print axioms affineLift_homeomorphism_two_topologies
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal SignedVariation Topology
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {S Ω X Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable {P : Y → Measure S} {T : Y → Measure Ω}
variable [∀ j, IsFiniteMeasure (P j)] [∀ j, IsFiniteMeasure (T j)]

theorem signedRowEquivalence_continuous_two_topologies
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T)
    (hTV : ∀ z, (E z).1.totalVariation univ=z.1.totalVariation univ)
    (hRows : ∀ j, E (signedPhysicalRow P j)=signedPhysicalRow T j) :
    @Continuous Y Y (liftVariationTopology P) (liftVariationTopology T) id ∧
      @Continuous Y Y (liftBanachWeakTopology P) (liftBanachWeakTopology T) id := by
  let L := E.toLinearMap.mkContinuous 1 (signedLinearEquiv_normContinuous T P E hTV)
  have hL : (L ∘ signedPhysicalRow P) = signedPhysicalRow T := funext hRows
  constructor
  · apply continuous_induced_rng.mpr
    change @Continuous Y (signedGeneratedBand T) (liftVariationTopology P) _ (signedPhysicalRow T)
    rw [← hL]
    letI : TopologicalSpace Y := liftVariationTopology P
    exact L.continuous.comp continuous_induced_dom
  · apply continuous_induced_rng.mpr
    change @Continuous Y (signedGeneratedBand T) (liftBanachWeakTopology P)
      (banachWeakTopology (signedGeneratedBand T)) (signedPhysicalRow T)
    rw [← hL]
    exact @Continuous.comp Y (signedGeneratedBand P) (signedGeneratedBand T)
      (liftBanachWeakTopology P) (banachWeakTopology (signedGeneratedBand P))
      (banachWeakTopology (signedGeneratedBand T)) _ _
      (continuousLinearMap_banachWeak L) continuous_induced_dom

theorem signedRowEquivalence_homeomorphism_two_topologies
    (E : signedGeneratedBand P ≃ₗ[ℝ] signedGeneratedBand T)
    (hTV : ∀ z, (E z).1.totalVariation univ=z.1.totalVariation univ)
    (hRows : ∀ j, E (signedPhysicalRow P j)=signedPhysicalRow T j) :
    liftVariationTopology P = liftVariationTopology T ∧
      liftBanachWeakTopology P = liftBanachWeakTopology T := by
  have h₁ := signedRowEquivalence_continuous_two_topologies E hTV hRows
  have h₂ := signedRowEquivalence_continuous_two_topologies E.symm
    (fun z => by simpa only [E.apply_symm_apply] using (hTV (E.symm z)).symm)
    (fun j => E.symm_apply_eq.mpr (hRows j).symm)
  refine ⟨le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  all_goals first
    | simpa only [continuous_iff_le_induced,induced_id] using h₁.1
    | simpa only [continuous_iff_le_induced,induced_id] using h₂.1
    | simpa only [continuous_iff_le_induced,induced_id] using h₁.2
    | simpa only [continuous_iff_le_induced,induced_id] using h₂.2

variable [MeasurableSpace X] [MeasurableSpace Z]
variable {p : S → X} (hp : Measurable p) {q : Ω → Z} (hq : Measurable q)
variable {μ : Measure X} {ν : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (hP : ∀ j, (P j).map p=μ) (hQ : ∀ j, (T j).map q=ν)

include hp hq hP hQ in
theorem metricLift_homeomorphism_two_topologies [Nonempty Y]
    (hFull : GeneratedCompleteLiftFamily P p μ) (hFull' : GeneratedCompleteLiftFamily T q ν)
    {R : ℕ→Set X} (hR : ∀ n, ObservationRankLevel P p μ {A | MeasurableSet A} n (R n)) (hR₂ : μ (R 2)ᶜ=0)
    {R' : ℕ→Set Z} (hR' : ∀ n, ObservationRankLevel T q ν {A | MeasurableSet A} n (R' n)) (hR'₂ : ν (R' 2)ᶜ=0)
    (hMass : ∀ y, T y univ=P y univ)
    (hIso : ∀ y z, overlapDistance (T y) (T z)=overlapDistance (P y) (P z)) :
    liftVariationTopology P = liftVariationTopology T ∧
      liftBanachWeakTopology P = liftBanachWeakTopology T := by
  obtain ⟨_,_,_,_,_,E,hE,_,hTV,_,_,_⟩ :=
    metricLift_reconstruction_with_weighted_formula hp hq hP hQ hFull hFull' hR hR₂ hR' hR'₂ hMass hIso
  exact signedRowEquivalence_homeomorphism_two_topologies E hTV hE.row_subtype

#print axioms metricLift_homeomorphism_two_topologies
end
end InvariantsAndUniversality.MeasureGeometry
