module
public import PrintedLocalCrossingMass
import all PrintedLocalCrossingMass
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.AEEqFun
public import SharpRepairFrontierMaps
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Thickening
import all SharpRepairFrontierMaps
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Metrizable.Urysohn
public section
open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped NNReal ENNReal Topology BoundedContinuousFunction MeasureTheory
namespace InvariantsUniversality.Transport.DisplacementTopology
universe u

section BoundedPolish
variable {Y : Type*} [MetricSpace Y] [Nonempty Y]

omit [Nonempty Y] in
private theorem min_dist_triangle (a b c : Y) :
    min (dist a c) 1≤min (dist a b) 1+min (dist b c) 1 := by
  by_cases h₁ : dist a b≤1
  · by_cases h₂ : dist b c≤1
    · simpa only [min_eq_left h₁,min_eq_left h₂] using
        (min_le_left (dist a c) 1).trans (dist_triangle a b c)
    · rw [min_eq_left h₁,min_eq_right (le_of_not_ge h₂)]
      linarith [min_le_right (dist a c) 1,dist_nonneg (x:=a) (y:=b)]
  · rw [min_eq_right (le_of_not_ge h₁)]
    linarith [min_le_right (dist a c) 1,le_min (dist_nonneg (x:=b) (y:=c)) (zero_le_one : (0:ℝ)≤1)]

private noncomputable def boundedDistanceReadout (y : Y) : Y→ᵇℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min (dist y z) 1, (continuous_const.dist continuous_id).min continuous_const⟩ 1
    (fun a b => by
      rw [Real.dist_eq]
      change |min (dist y a) 1-min (dist y b) 1|≤1
      have nn (a : Y) : 0≤min (dist y a) 1 := le_min dist_nonneg (by norm_num)
      exact abs_le.2 ⟨by linarith [nn a,min_le_right (dist y b) 1],
        by linarith [nn b,min_le_right (dist y a) 1]⟩)

private theorem boundedDistanceReadout_dist (x y : Y) :
    dist (boundedDistanceReadout x) (boundedDistanceReadout y) = min (dist x y) 1 := by
  apply le_antisymm
  · apply BoundedContinuousFunction.dist_le_iff_of_nonempty.2
    intro z
    rw [Real.dist_eq]
    change |min (dist x z) 1-min (dist y z) 1|≤min (dist x y) 1
    have hg := min_dist_triangle x y z
    have hh := min_dist_triangle y x z
    rw [dist_comm y x] at hh
    exact abs_le.2 ⟨by linarith,by linarith⟩
  · have h := BoundedContinuousFunction.dist_coe_le_dist y
      (f:=boundedDistanceReadout x) (g:=boundedDistanceReadout y)
    rw [Real.dist_eq] at h
    change |min (dist x y) 1-min (dist y y) 1|≤_ at h
    rw [dist_self,min_eq_left zero_le_one,sub_zero,abs_of_nonneg (le_min dist_nonneg zero_le_one)] at h
    exact h

private theorem boundedDistanceReadout_continuous :
    Continuous (boundedDistanceReadout : Y→Y→ᵇℝ) :=
  (show LipschitzWith 1 (boundedDistanceReadout : Y→Y→ᵇℝ) from
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [boundedDistanceReadout_dist,NNReal.coe_one,one_mul]
      exact min_le_left _ _).continuous

private theorem boundedDistanceReadout_norm (x : Y) : ‖boundedDistanceReadout x‖≤1 := by
  rw [← dist_zero_right]
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.2
  intro z
  rw [Real.dist_eq]
  change |min (dist x z) 1 - 0|≤1
  rw [sub_zero,abs_of_nonneg (le_min dist_nonneg (zero_le_one : (0:ℝ)≤1))]
  exact min_le_right _ _

private theorem boundedDistanceReadout_closed_range [CompleteSpace Y] :
    IsClosed (range (boundedDistanceReadout : Y→Y→ᵇℝ)) := by
  apply IsSeqClosed.isClosed
  intro F a hF ht
  choose y hy using hF
  have hT : Tendsto (fun n => boundedDistanceReadout (y n)) atTop (𝓝 a) := by
    convert ht using 1
    exact funext hy
  have hc : CauchySeq y := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.1 (hT.cauchySeq)
      (min ε 1) (lt_min hε (by norm_num))
    refine ⟨N,fun i hi j hj => ?_⟩
    have h := hN i hi j hj
    rw [boundedDistanceReadout_dist] at h
    by_contra H
    exact (not_le_of_gt h) (le_min ((min_le_left _ _).trans (le_of_not_gt H)) (min_le_right _ _))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨z,tendsto_nhds_unique (boundedDistanceReadout_continuous.continuousAt.tendsto.comp hz) hT⟩

/-- A physically bounded readout into a separable complete Banach
additive group, carrying exactly the truncated source metric. -/
structure BoundedSeparableMetricReadout (Y : Type u) [MetricSpace Y] where
  E : Type u
  groupNorm : NormedAddCommGroup E
  complete : @CompleteSpace E groupNorm.toMetricSpace.toPseudoMetricSpace.toUniformSpace
  secondCountable : @SecondCountableTopology E
    groupNorm.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  run : Y→E
  bound : ∀ y, @Norm.norm E groupNorm.toNorm (run y)≤1
  distance : ∀ x y, @Dist.dist E groupNorm.toMetricSpace.toDist (run x) (run y)=min (dist x y) 1
  closedRange : @IsClosed E groupNorm.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace (range run)

theorem exists_bounded_separable_metric_readout [CompleteSpace Y] [SecondCountableTopology Y] :
    Nonempty (BoundedSeparableMetricReadout Y) := by
  let W := Submodule.span ℝ (range (boundedDistanceReadout : Y→Y→ᵇℝ))
  let E := W.topologicalClosure
  have hS : IsSeparable (range (boundedDistanceReadout : Y→Y→ᵇℝ)) := by
    simpa only [image_univ] using (IsSeparable.of_separableSpace (univ : Set Y)).image
      boundedDistanceReadout_continuous
  have hE : IsSeparable (E : Set (Y→ᵇℝ)) := (hS.span (R:=ℝ)).closure
  let : SeparableSpace E := hE.separableSpace
  let : CompleteSpace E := W.isClosed_topologicalClosure.completeSpace_coe
  let f (y : Y) : E := ⟨boundedDistanceReadout y, W.le_topologicalClosure (Submodule.subset_span (mem_range_self y))⟩
  refine ⟨⟨E,inferInstance,inferInstance,inferInstance,f,?_,boundedDistanceReadout_dist,?_⟩⟩
  · intro y
    exact boundedDistanceReadout_norm y
  · have he : range f = Subtype.val ⁻¹' range (boundedDistanceReadout : Y→Y→ᵇℝ) := by
      ext z
      exact ⟨fun ⟨y,h⟩ => ⟨y,congrArg Subtype.val h⟩,
        fun ⟨y,h⟩ => ⟨y,Subtype.ext h⟩⟩
    rw [he]
    exact boundedDistanceReadout_closed_range.preimage continuous_subtype_val

end BoundedPolish

section PhysicalLZero

variable {X Y E : Type*} [MeasurableSpace X] [MetricSpace Y] [Nonempty Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (ν : Measure X) [IsFiniteMeasure ν] (e : Y→E)
  (hDist : ∀ y z, dist (e y) (e z)=min (dist y z) 1)
  (hNorm : ∀ y, ‖e y‖≤1)

include hDist in
omit [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem physical_readout_continuous : Continuous e :=
  (show LipschitzWith 1 e from LipschitzWith.of_dist_le_mul fun y z => by
    rw [hDist,NNReal.coe_one,one_mul]
    exact min_le_left _ _).continuous

include hDist in
omit [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem physical_readout_injective : Injective e := by
  intro x y h
  have hh : min (dist x y) 1=0 := by rw [← hDist,h,dist_self]
  rcases min_choice (dist x y) 1 with eq|eq
  · exact dist_eq_zero.1 (eq.symm.trans hh)
  · exact (one_ne_zero (eq.symm.trans hh)).elim

def readoutLpCarrier : Set (Lp E 1 ν) := {f | ∀ᵐ x ∂ν, f x∈range e}

omit [MetricSpace Y] [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsFiniteMeasure ν] in
theorem isClosed_readoutLpCarrier (hR : IsClosed (range e)) : IsClosed (readoutLpCarrier ν e) := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  obtain ⟨ns,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  have hMem (n : ℕ) : ∀ᵐ x ∂ν, (f (ns n)) x∈range e := hf (ns n)
  change ∀ᵐ x ∂ν, g x∈range e
  filter_upwards [hn,ae_all_iff.2 hMem] with x hx hX
  exact hR.mem_of_tendsto hx (Eventually.of_forall hX)

include hDist hNorm in
omit [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem readoutMemLp (f : X→ₘ[ν]Y) : MemLp (e∘f) 1 ν :=
  MemLp.of_bound ((physical_readout_continuous e hDist).comp_aestronglyMeasurable
    f.aestronglyMeasurable) 1 (Eventually.of_forall fun x => hNorm (f x))

noncomputable def readoutToLp (f : X→ₘ[ν]Y) : Lp E 1 ν :=
  (readoutMemLp ν e hDist hNorm f).toLp (e∘f)

include hDist hNorm in
omit [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem readoutToLp_ae (f : X→ₘ[ν]Y) : readoutToLp ν e hDist hNorm f =ᵐ[ν] e∘f :=
  MemLp.coeFn_toLp _

include hDist hNorm in
theorem physical_readout_range [CompleteSpace Y] :
    range (readoutToLp ν e hDist hNorm)=readoutLpCarrier ν e := by
  ext f
  constructor
  · rintro ⟨a,rfl⟩
    exact (readoutToLp_ae ν e hDist hNorm a).mono fun x hx => ⟨a x,hx.symm⟩
  · intro hf
    have contE := physical_readout_continuous e hDist
    have mE := contE.measurable.measurableEmbedding (physical_readout_injective e hDist)
    let g := mE.invFun
    have mg : Measurable g := mE.measurable_invFun
    let a : X→ₘ[ν]Y := AEEqFun.mk (g∘f) (mg.comp_aemeasurable (Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
    refine ⟨a,?_⟩
    rw [readoutToLp,← Lp.toLp_coeFn f (Lp.memLp f)]
    apply MemLp.toLp_congr
    have hea : a =ᵐ[ν] g∘f := AEEqFun.coeFn_mk _ _
    filter_upwards [hea,hf] with x hx hfx
    change e (a x)=f x
    obtain ⟨y,hy⟩ := hfx
    rw [hx,Function.comp_apply,← hy]
    exact congrArg e (mE.leftInverse_invFun y)

include hDist hNorm in
omit [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem physical_readout_Lp_injective : Injective (readoutToLp ν e hDist hNorm) := by
  intro a b h
  apply AEEqFun.ext
  have he := (MemLp.toLp_eq_toLp_iff (readoutMemLp ν e hDist hNorm a)
    (readoutMemLp ν e hDist hNorm b)).1 h
  exact he.mono fun x hx => physical_readout_injective e hDist hx

include hDist in
omit [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsFiniteMeasure ν] in
theorem tendstoInMeasure_iff_readout {ι : Type*} {F : ι→X→Y} {f : X→Y} {l : Filter ι} :
    TendstoInMeasure ν F l f ↔
    TendstoInMeasure ν (fun n => e∘F n) l (e∘f) := by
  simp only [tendstoInMeasure_iff_dist, Function.comp_apply,hDist]
  constructor
  · intro h ε ep
    by_cases he : ε≤1
    · simp only [le_min_iff,he,and_true]
      exact h ε ep
    · simp only [le_min_iff,he,and_false,ofPred_false,measure_empty]
      exact tendsto_const_nhds
  · intro h ε ep
    have hh := h (min ε 1) (lt_min ep (by norm_num))
    simp only [le_min_iff,min_le_right,and_true] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
      (fun n => measure_mono (fun x hx => (min_le_left _ _).trans hx))

include hDist hNorm in
omit [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem tendstoInMeasure_iff_physical_readout_Lp
    {F : ℕ→X→ₘ[ν]Y} {f : X→ₘ[ν]Y} :
    TendstoInMeasure ν (fun n => F n) atTop f ↔
      Tendsto (fun n => readoutToLp ν e hDist hNorm (F n)) atTop (𝓝 (readoutToLp ν e hDist hNorm f)) := by
  constructor
  · intro h
    have h₁ := (tendstoInMeasure_iff_readout ν e hDist).1 h
    have hf (n : ℕ) : MemLp (e∘F n) 1 ν := readoutMemLp ν e hDist hNorm (F n)
    have hg : MemLp (e∘f) 1 ν := readoutMemLp ν e hDist hNorm f
    have ui : UnifIntegrable (fun n => e∘F n) 1 ν := by
      apply unifIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hf n).aestronglyMeasurable)
      intro ε he
      refine ⟨2,fun n => ?_⟩
      have hE : {x | (2:ℝ≥0)≤‖(e∘F n) x‖₊}=∅ := eq_empty_iff_forall_notMem.2 (by
        intro x hx
        have hh : (2:ℝ)≤‖e (F n x)‖ := by exact_mod_cast hx
        linarith [hNorm (F n x)])
      rw [hE,indicator_empty]
      change eLpNorm (0:X→E) 1 ν≤ε
      rw [eLpNorm_zero]
      exact zero_le
    have hL := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
      (fun n => (hf n).aestronglyMeasurable) hg ui h₁
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    have hh n : eLpNorm ((readoutToLp ν e hDist hNorm (F n):X→E) -
        (readoutToLp ν e hDist hNorm f:X→E)) 1 ν = eLpNorm ((e∘F n)-(e∘f)) 1 ν := by
      apply eLpNorm_congr_ae
      exact (readoutToLp_ae ν e hDist hNorm (F n)).sub (readoutToLp_ae ν e hDist hNorm f)
    simpa only [hh] using hL
  · intro h
    apply (tendstoInMeasure_iff_readout ν e hDist).2
    exact TendstoInMeasure.congr (fun n => readoutToLp_ae ν e hDist hNorm (F n))
      (readoutToLp_ae ν e hDist hNorm f) (tendstoInMeasure_of_tendsto_Lp h)


end PhysicalLZero

section PolishLZero
universe v
variable {X : Type v} {Y : Type u} [MeasurableSpace X] [MetricSpace Y]
  [Nonempty Y] [CompleteSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure X) [IsFiniteMeasure ν]

/-- Topology on the actual a.e.-function type, characterized by convergence
in measure of all physical sequences, not a topology on selected charts. -/
structure PhysicalLZeroTopology where
  topology : TopologicalSpace (X→ₘ[ν]Y)
  polish : @PolishSpace (X→ₘ[ν]Y) topology
  exactSequence : ∀ (F : ℕ→X→ₘ[ν]Y) (f : X→ₘ[ν]Y),
    @Tendsto ℕ (X→ₘ[ν]Y) F atTop (@nhds _ topology f) ↔
      TendstoInMeasure ν (fun n => F n) atTop f

theorem exists_physical_LZero_topology_of_Lp_separable
    (hSep : ∀ (E : Type u) (ne : NormedAddCommGroup E),
      @SecondCountableTopology E
        ne.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace →
      @SecondCountableTopology (@Lp X E _ ne 1 ν) inferInstance) :
    Nonempty (PhysicalLZeroTopology (Y:=Y) ν) := by
  obtain ⟨M⟩ := exists_bounded_separable_metric_readout (Y:=Y)
  let : NormedAddCommGroup M.E := M.groupNorm
  let : CompleteSpace M.E := M.complete
  let : SecondCountableTopology M.E := M.secondCountable
  let : MeasurableSpace M.E := borel M.E
  let : BorelSpace M.E := ⟨rfl⟩
  let : SecondCountableTopology (Lp M.E 1 ν) := hSep M.E M.groupNorm M.secondCountable
  let e := readoutToLp ν M.run M.distance M.bound
  let T : TopologicalSpace (X→ₘ[ν]Y) := TopologicalSpace.induced e inferInstance
  let : TopologicalSpace (X→ₘ[ν]Y) := T
  have hI : IsInducing e := ⟨rfl⟩
  have hC : IsClosedEmbedding e := by
    refine ⟨⟨hI,physical_readout_Lp_injective ν M.run M.distance M.bound⟩,?_⟩
    rw [show e = readoutToLp ν M.run M.distance M.bound from rfl,physical_readout_range]
    exact isClosed_readoutLpCarrier ν M.run M.closedRange
  exact ⟨⟨T,hC.polishSpace,fun F f => hI.tendsto_nhds_iff.trans
    (tendstoInMeasure_iff_physical_readout_Lp ν M.run M.distance M.bound).symm⟩⟩


/-- Polish convergence in probability for a countably generated finite
law, still on the physical a.e.-function quotient. -/
theorem exists_physical_LZero_topology [MeasurableSpace.CountablyGenerated X] :
    Nonempty (PhysicalLZeroTopology (Y:=Y) ν) := by
  apply exists_physical_LZero_topology_of_Lp_separable ν
  intro E nrm sc
  let : NormedAddCommGroup E := nrm
  let : SecondCountableTopology E := sc
  let : Fact ((1:ℝ≥0∞)≤1) := ⟨le_rfl⟩
  let : Fact ((1:ℝ≥0∞)≠∞) := ⟨ENNReal.one_ne_top⟩
  infer_instance

end PolishLZero


section ConvergenceInterfaces
variable {X A B : Type*} [MeasurableSpace X] [MetricSpace A] [PseudoMetricSpace B] (ν : Measure X) [IsFiniteMeasure ν]

/-- Continuity along every physical sample suffices for sequencing a
moving readout; no uniform continuity or pointwise convergence is assumed. -/
theorem tendstoInMeasure_via_samplewise_continuity {a : ℕ→X→A} {b : X→A}
    {c : X→A→B} (h : TendstoInMeasure ν a atTop b)
    (hc : ∀ᵐ x ∂ν, Continuous (c x))
    (hm : ∀ n, AEStronglyMeasurable (fun x => c x (a n x)) ν) :
    TendstoInMeasure ν (fun n x => c x (a n x)) atTop (fun x => c x (b x)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).2
  intro ns hns
  obtain ⟨ms,hms,hm'⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hc,hm'] with x cx hx
  exact (cx.continuousAt (x:=b x)).tendsto.comp hx

omit [IsFiniteMeasure ν] in
/-- Equivalent finite reference laws give literally the same probability
convergence for all a.e.-measurable sequences. -/
theorem tendstoInMeasure_absolutelyContinuous {μ : Measure X} [IsFiniteMeasure μ]
    (h : μ≪ν) {a : ℕ→X→A} {b : X→A}
    (hm : ∀ n, AEStronglyMeasurable (a n) ν)
    (ht : TendstoInMeasure ν a atTop b) : TendstoInMeasure μ a atTop b := by
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).mono_ac h)).2 ?_
  intro ns hns
  obtain ⟨ms,hms,ha⟩ := (ht.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hms,h.ae_le ha⟩

end ConvergenceInterfaces

#print axioms exists_physical_LZero_topology
#print axioms exists_bounded_separable_metric_readout
#print axioms physical_readout_range
#print axioms tendstoInMeasure_iff_physical_readout_Lp

section JointReadouts
universe v

private theorem measurable_pointwise_limit {P Y : Type*} [MeasurableSpace P]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (F : ℕ→P→Y) (mF : ∀ n, Measurable (F n)) :
    ∃ read : P→Y, Measurable read ∧
      ∀ p : P, CauchySeq (fun n => F n p) → Tendsto (fun n => F n p) atTop (𝓝 (read p)) := by
  classical
  let L : Set P := {p | CauchySeq (fun n => F n p)}
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have rp (n : ℕ) : 0<r n := by dsimp [r]; positivity
  have rlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : L=⋂ n : ℕ, ⋃ k : ℕ, ⋂ i : {i : ℕ // k ≤ i}, ⋂ j : {j : ℕ // k ≤ j},
      {p | dist (F i.val p) (F j.val p)<r n} := by
    ext p
    simp only [mem_iInter,mem_iUnion, L,mem_ofPred_eq,Metric.cauchySeq_iff]
    constructor
    · intro h n
      obtain ⟨k,hk⟩ := h _ (rp n)
      exact ⟨k,fun i j => hk i.val i.property j.val j.property⟩
    · intro h ε ep
      obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 rlim ε ep
      have he := hN N le_rfl
      rw [Real.dist_eq,sub_zero,abs_of_pos (rp N)] at he
      obtain ⟨k,hk⟩ := h N
      exact ⟨k,fun i hi j hj => (hk ⟨i,hi⟩ ⟨j,hj⟩).trans he⟩
  have ml : MeasurableSet L := by
    rw [he]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => measurableSet_lt ((mF i.val).dist (mF j.val)) measurable_const
  let R (p : L) := (cauchySeq_tendsto_of_complete p.property).choose
  have ht (p : L) : Tendsto (fun n => F n p) atTop (𝓝 (R p)) :=
    (cauchySeq_tendsto_of_complete p.property).choose_spec
  have mr : Measurable R := measurable_of_tendsto_metrizable
    (fun n => (mF n).comp measurable_subtype_coe) (tendsto_pi_nhds.2 ht)
  obtain ⟨read,mRead,hRead⟩ :=
    (MeasurableEmbedding.subtype_coe ml).exists_measurable_extend mr (fun _ => inferInstance)
  refine ⟨read,mRead,fun p hp => ?_⟩
  have hE : read p=R ⟨p,hp⟩ := congrFun hRead (⟨p,hp⟩ : L)
  rw [hE]
  exact ht ⟨p,hp⟩

variable {X : Type v} {Y : Type u} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
  [MetricSpace Y] [Nonempty Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (ν : Measure X) [IsFiniteMeasure ν]

omit [MeasurableSpace.CountablyGenerated X] [Nonempty Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] in
private theorem readout_edist {E : Type u} [NormedAddCommGroup E]
    (e : Y→E) (hDist : ∀ y z, dist (e y) (e z)=min (dist y z) 1) (hNorm : ∀ y, ‖e y‖≤1)
    (a b : X→ₘ[ν]Y) :
    edist (readoutToLp ν e hDist hNorm a) (readoutToLp ν e hDist hNorm b)
      = ∫⁻ x, (min (edist (a x) (b x)) 1) ∂ν := by
  rw [Lp.edist_def,eLpNorm_one_eq_lintegral_enorm ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
  apply lintegral_congr_ae
  filter_upwards [readoutToLp_ae ν e hDist hNorm a, readoutToLp_ae ν e hDist hNorm b] with x ha hb
  change ‖readoutToLp ν e hDist hNorm a x - readoutToLp ν e hDist hNorm b x‖ₑ =
    min (edist (a x) (b x)) 1
  rw [ha,hb,Function.comp_apply,Function.comp_apply,← edist_eq_enorm_sub,edist_dist,hDist,edist_dist,
    ENNReal.ofReal_min,ENNReal.ofReal_one]

omit [MeasurableSpace.CountablyGenerated X] [Nonempty Y] [CompleteSpace Y] in
private theorem readout_small_error {E : Type u} [NormedAddCommGroup E]
    (e : Y→E) (hDist : ∀ y z, dist (e y) (e z)=min (dist y z) 1) (hNorm : ∀ y, ‖e y‖≤1)
    (a b : X→ₘ[ν]Y) {δ : ℝ≥0∞} (dp : δ≠0) (df : δ≤1)
    (he : edist (readoutToLp ν e hDist hNorm a) (readoutToLp ν e hDist hNorm b)<δ*δ) :
    ν {x | δ≤edist (a x) (b x)}≤δ := by
  have h := mul_meas_ge_le_lintegral₀ (μ:=ν) ((a.aemeasurable.edist b.aemeasurable).min (aemeasurable_const (b:=(1:ℝ≥0∞)))) δ
  have hs : {x | δ≤min (edist (a x) (b x)) 1}={x | δ≤edist (a x) (b x)} := by
    ext x
    simp only [mem_ofPred_eq,le_min_iff,df,and_true]
  have heq := readout_edist ν e hDist hNorm a b
  rw [hs,← heq] at h
  have dfin := ne_top_of_le_ne_top ENNReal.one_ne_top df
  calc
    ν {x | δ≤edist (a x) (b x)} = δ⁻¹*(δ*ν {x | δ≤edist (a x) (b x)}) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel dp dfin,one_mul]
    _ ≤ δ⁻¹*(δ*δ) := by
      gcongr 1
      exact h.trans he.le
    _ = δ := by rw [← mul_assoc,ENNReal.inv_mul_cancel dp dfin,one_mul]

set_option maxHeartbeats 4800000 in
/-- Joint Borel physical evaluation after a choice of representative.
The realization is exact separately a.e. for every actual function. -/
theorem exists_joint_borel_LZero_readout :
    ∃ T : PhysicalLZeroTopology (Y:=Y) ν, ∃ read : (X→ₘ[ν]Y)×X→Y,
      @Measurable _ _ ((@borel _ T.topology).prod ‹MeasurableSpace X›) _ read ∧
      ∀ f : X→ₘ[ν]Y, (fun x => read (f,x))=ᵐ[ν] f := by
  classical
  obtain ⟨M⟩ := exists_bounded_separable_metric_readout (Y:=Y)
  let : NormedAddCommGroup M.E := M.groupNorm
  let : CompleteSpace M.E := M.complete
  let : SecondCountableTopology M.E := M.secondCountable
  let : MeasurableSpace M.E := borel M.E
  let : BorelSpace M.E := ⟨rfl⟩
  let : Fact ((1:ℝ≥0∞)≤1) := ⟨le_rfl⟩
  let : Fact ((1:ℝ≥0∞)≠∞) := ⟨ENNReal.one_ne_top⟩
  let e := readoutToLp ν M.run M.distance M.bound
  let T : TopologicalSpace (X→ₘ[ν]Y) := TopologicalSpace.induced e inferInstance
  let : TopologicalSpace (X→ₘ[ν]Y) := T
  let : MeasurableSpace (X→ₘ[ν]Y) := borel _
  let : BorelSpace (X→ₘ[ν]Y) := ⟨rfl⟩
  have hI : IsInducing e := ⟨rfl⟩
  have hC : IsClosedEmbedding e := by
    refine ⟨⟨hI,physical_readout_Lp_injective ν M.run M.distance M.bound⟩,?_⟩
    rw [show e = readoutToLp ν M.run M.distance M.bound from rfl,physical_readout_range]
    exact isClosed_readoutLpCarrier ν M.run M.closedRange
  let : PolishSpace (X→ₘ[ν]Y) := hC.polishSpace
  let T' : PhysicalLZeroTopology (Y:=Y) ν :=
    ⟨T,hC.polishSpace,fun F f => hI.tendsto_nhds_iff.trans
      (tendstoInMeasure_iff_physical_readout_Lp ν M.run M.distance M.bound).symm⟩
  let : Nonempty (X→ₘ[ν]Y) := ⟨AEEqFun.const X (Classical.choice ‹Nonempty Y›)⟩
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq (X→ₘ[ν]Y)
  let δ (n : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ n
  have dp (n : ℕ) : δ n≠0 := pow_ne_zero _ (by simp)
  have df (n : ℕ) : δ n≤1 := by
    exact pow_le_one₀ (by positivity : 0≤(2:ℝ≥0∞)⁻¹) (by norm_num)
  have da : Tendsto δ atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hChoice (n : ℕ) (f : X→ₘ[ν]Y) : ∃ k, edist (e (a k)) (e f)<δ n*δ n := by
    have hO : IsOpen {b | edist (e b) (e f)<δ n*δ n} :=
      isOpen_lt (hI.continuous.edist continuous_const) continuous_const
    have hO' : f∈{b | edist (e b) (e f)<δ n*δ n} := by
      change edist (e f) (e f)<_
      rw [edist_self]
      exact ENNReal.mul_pos (dp n) (dp n)
    obtain ⟨_,hp,⟨k,rfl⟩⟩ := ha.inter_open_nonempty _ hO ⟨f,hO'⟩
    exact ⟨k,hp⟩
  let k (n : ℕ) (f : X→ₘ[ν]Y) := Nat.find (hChoice n f)
  have mk (n : ℕ) : Measurable (k n) := measurable_find (hChoice n) (fun j =>
    (isOpen_lt (continuous_const.edist hI.continuous) continuous_const).measurableSet)
  let F (n : ℕ) (p : (X→ₘ[ν]Y)×X) := a (k n p.1) p.2
  have mF (n : ℕ) : Measurable (F n) :=
    let ev : ℕ×X→Y := fun p => a p.1 p.2
    have mev : Measurable ev := measurable_from_prod_countable_right fun j => (a j).measurable
    mev.comp
      (((mk n).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨R,mR,hR⟩ := measurable_pointwise_limit F mF
  refine ⟨T',R,mR,fun f => ?_⟩
  have hMass (n : ℕ) : ν {x | δ n≤edist (F n (f,x)) (f x)}≤δ n :=
    readout_small_error ν M.run M.distance M.bound (a (k n f)) f (dp n) (df n)
      (Nat.find_spec (hChoice n f))
  have hSum : (∑' n,ν {x | δ n≤edist (F n (f,x)) (f x)})≠∞ :=
    ne_top_of_le_ne_top (by
      change (∑' n,(2:ℝ≥0∞)⁻¹ ^ n)≠∞
      rw [ENNReal.tsum_geometric]
      norm_num) (ENNReal.tsum_le_tsum hMass)
  have hAE : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, edist (F n (f,x)) (f x)<δ n := by
    rw [ae_iff]
    have hZero : ν {x | ∃ᶠ n in atTop, δ n≤edist (F n (f,x)) (f x)}=0 :=
      measure_setOfPred_frequently_eq_zero hSum
    simpa only [Filter.Frequently,not_le] using hZero
  filter_upwards [hAE] with x hx
  have he : Tendsto (fun n => F n (f,x)) atTop (𝓝 (f x)) := by
    apply EMetric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hx,da.eventually (gt_mem_nhds hε)] with n h1 h2
    exact h1.trans h2
  exact tendsto_nhds_unique (hR (f,x) he.cauchySeq) he

end JointReadouts

#print axioms exists_joint_borel_LZero_readout

section GroupContinuity

variable {X A B : Type*} [MeasurableSpace X] [MetricSpace A] [MetricSpace B]
  (ν : Measure X) [IsFiniteMeasure ν]

theorem tendstoInMeasure_prodMk {F : ℕ→X→A} {H : ℕ→X→B} {f : X→A} {h : X→B}
    (hF : TendstoInMeasure ν F atTop f) (hH : TendstoInMeasure ν H atTop h)
    (mF : ∀ n, AEStronglyMeasurable (F n) ν) (mH : ∀ n, AEStronglyMeasurable (H n) ν) :
    TendstoInMeasure ν (fun n x => (F n x,H n x)) atTop (fun x => (f x,h x)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mF n).prodMk (mH n))).2
  intro ns hs
  obtain ⟨ms,hm,h1⟩ := (hF.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ks,hk,h2⟩ := (hH.comp (hs.tendsto_atTop.comp hm.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨ms∘ks,hm.comp hk,?_⟩
  filter_upwards [h1,h2] with x hx hy
  exact (hx.comp hk.tendsto_atTop).prodMk_nhds hy

variable {G : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G]

omit [MetricSpace A] [MetricSpace B] in
/-- The topology certified by the physical L⁰ theorem makes the *actual
pointwise almost-everywhere* multiplication and inversion continuous. -/
theorem physical_LZero_isTopologicalGroup (T : PhysicalLZeroTopology (Y:=G) ν) :
    @IsTopologicalGroup (X→ₘ[ν]G) T.topology _ := by
  let : TopologicalSpace (X→ₘ[ν]G) := T.topology
  let : PolishSpace (X→ₘ[ν]G) := T.polish
  have hMul : Continuous (fun p : (X→ₘ[ν]G)×(X→ₘ[ν]G) => p.1*p.2) := by
    apply continuous_iff_seqContinuous.2
    intro s q h
    have h1 := (T.exactSequence (fun n => (s n).1) q.1).1 (continuous_fst.continuousAt.tendsto.comp h)
    have h2 := (T.exactSequence (fun n => (s n).2) q.2).1 (continuous_snd.continuousAt.tendsto.comp h)
    have hp := tendstoInMeasure_prodMk ν h1 h2 (fun n => (s n).1.aestronglyMeasurable)
      (fun n => (s n).2.aestronglyMeasurable)
    have hs (n : ℕ) : AEStronglyMeasurable (fun x => (s n).1 x*(s n).2 x) ν :=
      ((s n).1.aestronglyMeasurable).mul ((s n).2.aestronglyMeasurable)
    have he := tendstoInMeasure_via_samplewise_continuity ν hp
      (c:=fun (_ : X) (p : G×G) => p.1*p.2) (Eventually.of_forall fun _ => continuous_mul) hs
    apply (T.exactSequence (fun n => (s n).1*(s n).2) (q.1*q.2)).2
    exact TendstoInMeasure.congr (fun n => (AEEqFun.coeFn_mul (s n).1 (s n).2).symm)
      ((AEEqFun.coeFn_mul q.1 q.2).symm) he
  have hInv : Continuous (fun p : X→ₘ[ν]G => p⁻¹) := by
    apply continuous_iff_seqContinuous.2
    intro s q h
    have h1 := (T.exactSequence s q).1 h
    have he := tendstoInMeasure_via_samplewise_continuity ν h1
      (c:=fun (_ : X) (g : G) => g⁻¹) (Eventually.of_forall fun _ => continuous_inv)
      (fun n => (s n).aestronglyMeasurable.inv)
    apply (T.exactSequence (fun n => (s n)⁻¹) q⁻¹).2
    exact TendstoInMeasure.congr (fun n => (AEEqFun.coeFn_inv (s n)).symm)
      ((AEEqFun.coeFn_inv q).symm) he
  let : ContinuousMul (X→ₘ[ν]G) := ⟨hMul⟩
  let : ContinuousInv (X→ₘ[ν]G) := ⟨hInv⟩
  exact ⟨⟩

end GroupContinuity

#print axioms physical_LZero_isTopologicalGroup
end InvariantsUniversality.Transport.DisplacementTopology

open Set Filter Function MeasureTheory MeasurableSpace
open scoped ENNReal symmDiff
namespace InvariantsUniversality.Transport.OrbitalBorelTests

variable {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
variable (μ : Measure X) [SigmaFinite μ]

private theorem bimeasurable_countable_generating_pi
    [MeasurableSpace.CountablyGenerated X] :
    ∃ A : Set (Set X), A.Countable ∧ IsPiSystem A ∧
      ‹MeasurableSpace X›=MeasurableSpace.generateFrom A ∧
      (∀ i, spanningSets μ i∈A) := by
  let C := countableGeneratingSet X ∪ range (spanningSets μ)
  let A := generateSetAlgebra C
  have cA : A.Countable := countable_generateSetAlgebra
    (countable_countableGeneratingSet.union (countable_range _))
  have eA : ‹MeasurableSpace X› = MeasurableSpace.generateFrom A := by
    apply le_antisymm
    · rw [← generateFrom_countableGeneratingSet (α:=X)]
      exact generateFrom_mono (subset_union_left.trans self_subset_generateSetAlgebra)
    · apply generateFrom_le
      intro s hs
      induction hs using generateSetAlgebra_induction with
      | base S hS =>
        rcases hS with h|⟨i,rfl⟩
        · exact (generateFrom_countableGeneratingSet (α:=X)) ▸ measurableSet_generateFrom h
        · exact measurableSet_spanningSets μ i
      | empty => exact MeasurableSet.empty
      | compl _ _ h => exact h.compl
      | union _ _ _ _ h₁ h₂ => exact h₁.union h₂
  exact ⟨A,cA,(fun _ h₁ _ h₂ _ => isSetAlgebra_generateSetAlgebra.inter_mem h₁ h₂),eA,
    fun i => self_subset_generateSetAlgebra (Or.inr (mem_range_self i))⟩

/-- All truly σ-finite preservation tests on a jointly Borel field are Borel.
The generating family includes physical finite-mass exhaustion sets. -/
theorem measurableSet_action_preserving [MeasurableSpace.CountablyGenerated X]
    {F : P×X→X} (mF : Measurable F) :
    MeasurableSet {p | Measure.map (F∘Prod.mk p) μ=μ} := by
  obtain ⟨A,cA,pA,gA,sA⟩ := bimeasurable_countable_generating_pi μ
  let : Countable A := cA.to_subtype
  have hm (s : A) : MeasurableSet (s : Set X) := by
    rw [gA]
    exact measurableSet_generateFrom s.property
  have he : {p | Measure.map (F∘Prod.mk p) μ=μ} =
      ⋂ s : A, {p | μ (Prod.mk p ⁻¹' (F ⁻¹' s.val))=μ s.val} := by
    ext p
    rw [mem_iInter]
    change Measure.map (F∘Prod.mk p) μ=μ ↔ _
    constructor
    · intro hp s
      change μ (Prod.mk p ⁻¹' (F ⁻¹' s.val))=μ s.val
      rw [← show (F∘Prod.mk p) ⁻¹' s.val=Prod.mk p ⁻¹' (F ⁻¹' s.val) from rfl,
        ← Measure.map_apply (mF.comp measurable_prodMk_left) (hm s),hp]
    · intro hp
      symm
      apply Measure.ext_of_generateFrom_of_iUnion A (spanningSets μ) gA pA
        (iUnion_spanningSets μ) sA (fun n => (measure_spanningSets_lt_top μ n).ne)
      intro s hs
      rw [Measure.map_apply (mF.comp measurable_prodMk_left) (hm ⟨s,hs⟩)]
      exact (hp ⟨s,hs⟩).symm
  rw [he]
  exact MeasurableSet.iInter fun s => measurableSet_eq_fun
    (measurable_measure_prodMk_left (mF (hm s))) measurable_const

/-- The two literal inverse equations are read simultaneously in the
completion of the original σ-finite measure. -/
theorem measurableSet_action_inverse [MeasurableEq X]
    {F H : P×X→X} (mF : Measurable F) (mH : Measurable H) :
    MeasurableSet {p | ∀ᵐ x ∂μ, F (p,H (p,x))=x ∧ H (p,F (p,x))=x} := by
  let bad : Set (P×X) := {q | ¬ (F (q.1,H q)=q.2 ∧ H (q.1,F q)=q.2)}
  have mb : MeasurableSet bad := ((measurableSet_eq_fun
    (mF.comp (measurable_fst.prodMk mH)) measurable_snd).inter
    (measurableSet_eq_fun (mH.comp (measurable_fst.prodMk mF)) measurable_snd)).compl
  have he : {p | ∀ᵐ x ∂μ, F (p,H (p,x))=x ∧ H (p,F (p,x))=x}=
      {p | μ (Prod.mk p ⁻¹' bad)=0} := by
    ext p
    exact ae_iff
  rw [he]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left mb) measurable_const

/-- Exact truth of each finite-body crossing/payoff under the physical
representative: no weak topology on the automorphism group used. -/
theorem measurable_action_finite_set_displacement
    {F : P×X→X} (mF : Measurable F) {A : Set X} (mA : MeasurableSet A) :
    Measurable (fun p => μ (((F∘Prod.mk p) ⁻¹' A) ∆ A)) := by
  let R : Set (P×X) := (F ⁻¹' A) ∆ (Prod.snd ⁻¹' A)
  exact measurable_measure_prodMk_left (ν:=μ) ((mF mA).symmDiff (measurable_snd mA) :
      MeasurableSet R)

#print axioms measurableSet_action_preserving
#print axioms measurableSet_action_inverse
#print axioms measurable_action_finite_set_displacement
end InvariantsUniversality.Transport.OrbitalBorelTests

open MeasureTheory Function Filter Set Topology
open scoped MeasureTheory Topology symmDiff ENNReal
namespace InvariantsUniversality.Transport.OrbitalAlgebra
noncomputable section

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [BorelSpace X]
variable {μ ν : Measure X}

variable [SecondCountableTopology X]

private def aeIdentity (ν : Measure X) : X→ₘ[ν]X :=
  AEEqFun.mk id continuous_id.stronglyMeasurable.aestronglyMeasurable

private theorem aeIdentity_eq (ν : Measure X) : (aeIdentity ν : X→X)=ᵐ[ν] id :=
  AEEqFun.coeFn_mk _ _

omit [SecondCountableTopology X] in
private theorem aeMapQMP (hμν : μ≪ν) (hνμ : ν≪μ) {b : X→ₘ[ν]X}
    (hb : Measure.map b μ=μ) : QuasiMeasurePreserving b ν ν := by
  refine ⟨b.measurable,?_⟩
  have h := hνμ.map b.measurable
  rw [hb] at h
  exact h.trans hμν

private def aeMapComp (hμν : μ≪ν) (hνμ : ν≪μ) (a b : X→ₘ[ν]X)
    (hb : Measure.map b μ=μ) : X→ₘ[ν]X :=
  a.compQuasiMeasurePreserving b (aeMapQMP hμν hνμ hb)

omit [SecondCountableTopology X] in
private theorem aeMapComp_eq (hμν : μ≪ν) (hνμ : ν≪μ) (a b : X→ₘ[ν]X)
    (hb : Measure.map b μ=μ) :
    (aeMapComp hμν hνμ a b hb : X→X)=ᵐ[ν] a∘b := AEEqFun.coeFn_compQuasiMeasurePreserving _ _

omit [SecondCountableTopology X] in
private theorem aeMapComp_preserves (hμν : μ≪ν) (hνμ : ν≪μ) {a b : X→ₘ[ν]X}
    (ha : Measure.map a μ=μ) (hb : Measure.map b μ=μ) :
    Measure.map (aeMapComp hμν hνμ a b hb) μ=μ := by
  have hEq := hμν.ae_le (aeMapComp_eq hμν hνμ a b hb)
  rw [Measure.map_congr hEq,← Measure.map_map a.measurable b.measurable,hb,ha]

omit [SecondCountableTopology X] in
private theorem aeAncestor_comp_ae (hμν : μ≪ν) (hνμ : ν≪μ)
    {b : X→ₘ[ν]X} (hb : Measure.map b μ=μ) {f g : X→X} (he : f=ᵐ[ν]g) :
    f∘b=ᵐ[ν]g∘b := he.comp_tendsto (aeMapQMP hμν hνμ hb).tendsto_ae

/-- A literal invertible measure-preserving operation modulo a.e.
equivalence, storing both its physical maps on the unchanged space. -/
structure PhysicalAEAuto (μ ν : Measure X) where
  forward : X→ₘ[ν]X
  inverse : X→ₘ[ν]X
  map_forward : Measure.map forward μ=μ
  map_inverse : Measure.map inverse μ=μ
  inv_fwd : (inverse∘forward : X→X)=ᵐ[ν] id
  fwd_inv : (forward∘inverse : X→X)=ᵐ[ν] id

variable (hμν : μ≪ν) (hνμ : ν≪μ)

include hμν hνμ in
omit [SecondCountableTopology X] in
private theorem PhysicalAEAuto.ext_forward (a b : PhysicalAEAuto μ ν)
    (h : a.forward=b.forward) : a=b := by
  have he : a.inverse=b.inverse := by
    apply AEEqFun.ext
    have ha := aeAncestor_comp_ae hμν hνμ b.map_inverse a.inv_fwd
    have hb := b.fwd_inv
    filter_upwards [ha,hb] with x hx hy
    change a.inverse (a.forward (b.inverse x))=b.inverse x at hx
    rw [h] at hx
    change b.forward (b.inverse x)=x at hy
    rwa [hy] at hx
  cases a
  cases b
  cases h
  cases he
  rfl

private def PhysicalAEAuto.identity (hμν : μ≪ν) : PhysicalAEAuto μ ν := by
  have hm : Measure.map (aeIdentity ν : X→X) μ=μ :=
    (Measure.map_congr (hμν.ae_le (aeIdentity_eq ν))).trans Measure.map_id
  refine ⟨aeIdentity ν,aeIdentity ν,hm,hm,?_,?_⟩ <;>
    (filter_upwards [aeIdentity_eq ν] with x hx; exact congrArg (aeIdentity ν : X→X) hx |>.trans hx)

def PhysicalAEAuto.inverseOp (a : PhysicalAEAuto μ ν) : PhysicalAEAuto μ ν :=
  ⟨a.inverse,a.forward,a.map_inverse,a.map_forward,a.fwd_inv,a.inv_fwd⟩

def PhysicalAEAuto.compose (a b : PhysicalAEAuto μ ν) : PhysicalAEAuto μ ν := by
  let c := aeMapComp hμν hνμ a.forward b.forward b.map_forward
  let d := aeMapComp hμν hνμ b.inverse a.inverse a.map_inverse
  have hc : Measure.map c μ=μ := aeMapComp_preserves hμν hνμ a.map_forward b.map_forward
  have hd : Measure.map d μ=μ := aeMapComp_preserves hμν hνμ b.map_inverse a.map_inverse
  refine ⟨c,d,hc,hd,?_,?_⟩
  · have hC := aeMapComp_eq hμν hνμ a.forward b.forward b.map_forward
    have hD := aeAncestor_comp_ae hμν hνμ hc
      (aeMapComp_eq hμν hνμ b.inverse a.inverse a.map_inverse)
    have ha := aeAncestor_comp_ae hμν hνμ b.map_forward a.inv_fwd
    filter_upwards [hC,hD,ha,b.inv_fwd] with x h1 h2 h3 h4
    change d (c x)=x
    change c x = a.forward (b.forward x) at h1
    change d (c x)=b.inverse (a.inverse (c x)) at h2
    change a.inverse (a.forward (b.forward x))=b.forward x at h3
    change b.inverse (b.forward x)=x at h4
    rw [h2,h1,h3,h4]
  · have hD := aeMapComp_eq hμν hνμ b.inverse a.inverse a.map_inverse
    have hC := aeAncestor_comp_ae hμν hνμ hd
      (aeMapComp_eq hμν hνμ a.forward b.forward b.map_forward)
    have hb := aeAncestor_comp_ae hμν hνμ a.map_inverse b.fwd_inv
    filter_upwards [hD,hC,hb,a.fwd_inv] with x h1 h2 h3 h4
    change c (d x)=x
    change d x = b.inverse (a.inverse x) at h1
    change c (d x)=a.forward (b.forward (d x)) at h2
    change b.forward (b.inverse (a.inverse x))=a.inverse x at h3
    change a.forward (a.inverse x)=x at h4
    rw [h2,h1,h3,h4]

include hμν hνμ in
omit [SecondCountableTopology X] in
theorem PhysicalAEAuto.compose_forward (a b : PhysicalAEAuto μ ν) :
    ((a.compose hμν hνμ b).forward : X→X)=ᵐ[ν] a.forward∘b.forward :=
  aeMapComp_eq hμν hνμ a.forward b.forward b.map_forward

private theorem PhysicalAEAuto.identity_compose (a : PhysicalAEAuto μ ν) :
    (identity hμν).compose hμν hνμ a=a := by
  apply ext_forward hμν hνμ
  apply AEEqFun.ext
  exact (compose_forward hμν hνμ _ _).trans (aeAncestor_comp_ae hμν hνμ a.map_forward (aeIdentity_eq ν))

private theorem PhysicalAEAuto.inverse_compose (a : PhysicalAEAuto μ ν) :
    (inverseOp a).compose hμν hνμ a=identity hμν := by
  apply ext_forward hμν hνμ
  apply AEEqFun.ext
  exact (compose_forward hμν hνμ _ _).trans (a.inv_fwd.trans (aeIdentity_eq ν).symm)

omit [SecondCountableTopology X] in
private theorem PhysicalAEAuto.compose_assoc (a b c : PhysicalAEAuto μ ν) :
    (a.compose hμν hνμ b).compose hμν hνμ c=a.compose hμν hνμ (b.compose hμν hνμ c) := by
  apply ext_forward hμν hνμ
  apply AEEqFun.ext
  have h1 := compose_forward hμν hνμ (a.compose hμν hνμ b) c
  have h2 := aeAncestor_comp_ae hμν hνμ c.map_forward (compose_forward hμν hνμ a b)
  have h3 := compose_forward hμν hνμ a (b.compose hμν hνμ c)
  have h4 := compose_forward hμν hνμ b c
  filter_upwards [h1,h2,h3,h4] with x e1 e2 e3 e4
  exact e1.trans (e2.trans ((congrArg (a.forward : X→X) e4).symm.trans e3.symm))

/-- Actual automorphism group on the same physical almost-everywhere
maps, with no assumed topology. -/
@[instance_reducible] def PhysicalAEAuto.group : Group (PhysicalAEAuto μ ν) :=
  let _ : One (PhysicalAEAuto μ ν) := ⟨identity hμν⟩
  let _ : Inv (PhysicalAEAuto μ ν) := ⟨inverseOp⟩
  let _ : Mul (PhysicalAEAuto μ ν) := ⟨compose hμν hνμ⟩
  { mul_assoc := compose_assoc hμν hνμ
    one_mul := identity_compose hμν hνμ
    mul_one := by
      intro a
      apply ext_forward hμν hνμ
      apply AEEqFun.ext
      exact (compose_forward hμν hνμ _ _).trans ((aeIdentity_eq ν).mono fun x hx =>
        congrArg (a.forward : X→X) hx)
    inv_mul_cancel := inverse_compose hμν hνμ }


section OrbitalAction
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace.PseudoMetrizableSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X]

/-- The actual orbit map induced by a physical displacement, modulo
the original a.e. relation. No freeness is assumed. -/
def aeActionImage (mAct : Measurable (fun p : G×X => p.1 • p.2)) (a : X→ₘ[ν]G) :
    X→ₘ[ν]X :=
  AEEqFun.mk (fun x => a x • x) ((mAct.comp (a.measurable.prodMk measurable_id)).aestronglyMeasurable)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem aeActionImage_eq (mAct : Measurable (fun p : G×X => p.1 • p.2)) (a : X→ₘ[ν]G) :
    (aeActionImage mAct a : X→X)=ᵐ[ν] fun x => a x • x :=
  AEEqFun.coeFn_mk _ _

omit [SecondCountableTopology G] in
theorem same_ae_action_right_multiplier
    (mAct : Measurable (fun p : G×X => p.1 • p.2))
    {a b : X→ₘ[ν]G} (h : aeActionImage mAct a=aeActionImage mAct b) (z : X→ₘ[ν]G) :
    aeActionImage mAct (z*(a⁻¹*b))=aeActionImage mAct z := by
  apply AEEqFun.ext
  have he : (fun x => a x • x)=ᵐ[ν] fun x => b x • x :=
    (aeActionImage_eq mAct a).symm.trans (h ▸ aeActionImage_eq mAct b)
  filter_upwards [he,aeActionImage_eq mAct (z*(a⁻¹*b)),aeActionImage_eq mAct z,
    AEEqFun.coeFn_mul z (a⁻¹*b),AEEqFun.coeFn_mul a⁻¹ b,AEEqFun.coeFn_inv a] with x e h1 h2 h3 h4 h5
  rw [h1,h2]
  have l3 : (z*(a⁻¹*b)) x=z x*(a⁻¹*b) x := h3
  have l4 : (a⁻¹*b) x=a⁻¹ x*b x := h4
  have l5 : a⁻¹ x=(a x)⁻¹ := h5
  rw [l3,l4,l5,mul_smul,mul_smul,← e,inv_smul_smul]

include hμν hνμ in
omit [SecondCountableTopology G] in
private theorem compose_displacement
    (mAct : Measurable (fun p : G×X => p.1 • p.2))
    (a b : PhysicalAEAuto μ ν) {A B : X→ₘ[ν]G}
    (ha : aeActionImage mAct A=a.forward) (hb : aeActionImage mAct B=b.forward) :
    aeActionImage mAct ((A.compQuasiMeasurePreserving b.forward
      (aeMapQMP hμν hνμ b.map_forward))*B)=(a.compose hμν hνμ b).forward := by
  let C := A.compQuasiMeasurePreserving b.forward (aeMapQMP hμν hνμ b.map_forward)
  have aeq : (a.forward : X→X)=ᵐ[ν] fun x => A x • x := ha ▸ aeActionImage_eq mAct A
  have beq : (b.forward : X→X)=ᵐ[ν] fun x => B x • x := hb ▸ aeActionImage_eq mAct B
  have ci := AEEqFun.coeFn_compQuasiMeasurePreserving A (aeMapQMP hμν hνμ b.map_forward)
  apply AEEqFun.ext
  filter_upwards [aeActionImage_eq mAct (C*B),AEEqFun.coeFn_mul C B,ci,beq,
    aeAncestor_comp_ae hμν hνμ b.map_forward aeq,PhysicalAEAuto.compose_forward hμν hνμ a b] with x h1 h2 h3 h4 h5 h6
  change (aeActionImage mAct (C*B)) x=(a.compose hμν hνμ b).forward x
  change a.forward (b.forward x) = A (b.forward x) • b.forward x at h5
  change (a.compose hμν hνμ b).forward x=a.forward (b.forward x) at h6
  change C x=A (b.forward x) at h3
  rw [h1,h6,h5]
  have h2' : (C*B) x=C x*B x := h2
  rw [h2',h3,mul_smul,← h4]

include hμν hνμ in
omit [SecondCountableTopology G] in
private theorem invert_displacement
    (mAct : Measurable (fun p : G×X => p.1 • p.2))
    (a : PhysicalAEAuto μ ν) {A : X→ₘ[ν]G}
    (ha : aeActionImage mAct A=a.forward) :
    aeActionImage mAct ((A.compQuasiMeasurePreserving a.inverse
      (aeMapQMP hμν hνμ a.map_inverse))⁻¹)=a.inverse := by
  let C := A.compQuasiMeasurePreserving a.inverse (aeMapQMP hμν hνμ a.map_inverse)
  have aeq : (a.forward : X→X)=ᵐ[ν] fun x => A x • x := ha ▸ aeActionImage_eq mAct A
  have ci := AEEqFun.coeFn_compQuasiMeasurePreserving A (aeMapQMP hμν hνμ a.map_inverse)
  apply AEEqFun.ext
  filter_upwards [aeActionImage_eq mAct C⁻¹,AEEqFun.coeFn_inv C,ci,a.fwd_inv,
    aeAncestor_comp_ae hμν hνμ a.map_inverse aeq] with x h1 h2 h3 h4 h5
  change (aeActionImage mAct C⁻¹) x=a.inverse x
  change a.forward (a.inverse x) = A (a.inverse x) • a.inverse x at h5
  change a.forward (a.inverse x)=x at h4
  change C x=A (a.inverse x) at h3
  have h2' : C⁻¹ x=(C x)⁻¹ := h2
  rw [h1,h2',h3]
  calc
    (A (a.inverse x))⁻¹ • x = (A (a.inverse x))⁻¹ • (A (a.inverse x) • a.inverse x) :=
      congrArg (fun z : X => (A (a.inverse x))⁻¹ • z) (h4.symm.trans h5)
    _ = a.inverse x := inv_smul_smul _ _

include hμν hνμ in
/-- Algebraic orbit full group: no assumption of freeness, no point
restriction, and no chosen displacement promoted to an invariant. -/
def physicalOrbitFullSubgroup (mAct : Measurable (fun p : G×X => p.1 • p.2)) :
    @Subgroup (PhysicalAEAuto μ ν) (PhysicalAEAuto.group hμν hνμ) := by
  let : Group (PhysicalAEAuto μ ν) := PhysicalAEAuto.group hμν hνμ
  let U : Set (PhysicalAEAuto μ ν) := {a | ∃ A : X→ₘ[ν]G, aeActionImage mAct A=a.forward}
  refine { carrier := U, one_mem' := ?_, mul_mem' := ?_, inv_mem' := ?_ }
  · rintro a b ⟨A,ha⟩ ⟨B,hb⟩
    exact ⟨_,compose_displacement hμν hνμ mAct a b ha hb⟩
  · refine ⟨1,?_⟩
    change aeActionImage mAct (1 : X→ₘ[ν]G)=aeIdentity ν
    apply AEEqFun.ext
    filter_upwards [aeActionImage_eq mAct (1 : X→ₘ[ν]G),
      AEEqFun.coeFn_one (α:=X) (β:=G) (μ:=ν),aeIdentity_eq ν] with x h1 h2 h3
    rw [h1]
    change (1:X→ₘ[ν]G) x=1 at h2
    rw [h2,one_smul]
    exact h3.symm
  · rintro a ⟨A,ha⟩
    exact ⟨_,invert_displacement hμν hνμ mAct a ha⟩


include hμν hνμ in
abbrev PhysicalOrbitFullGroup (mAct : Measurable (fun p : G×X => p.1 • p.2)) :=
    ↥(physicalOrbitFullSubgroup hμν hνμ mAct)

include hμν hνμ in
/-- Every possible displacement whose actual map belongs to the orbit
full group. This type retains the exact prequotient, not one selector. -/
abbrev PhysicalDisplacements (mAct : Measurable (fun p : G×X => p.1 • p.2)) :=
    {d : X→ₘ[ν]G // ∃ a : PhysicalOrbitFullGroup hμν hνμ mAct, aeActionImage mAct d=a.val.forward}

include hμν hνμ in
def physicalDisplacementProjection (mAct : Measurable (fun p : G×X => p.1 • p.2)) :
    PhysicalDisplacements hμν hνμ mAct→PhysicalOrbitFullGroup hμν hνμ mAct :=
  fun d => d.property.choose

include hμν hνμ in
omit [SecondCountableTopology G] in
theorem physicalDisplacementProjection_forward (mAct : Measurable (fun p : G×X => p.1 • p.2))
    (d : PhysicalDisplacements hμν hνμ mAct) :
    aeActionImage mAct d.val=(physicalDisplacementProjection hμν hνμ mAct d).val.forward :=
  d.property.choose_spec

include hμν hνμ in
omit [SecondCountableTopology G] in
theorem physicalDisplacementProjection_surjective (mAct : Measurable (fun p : G×X => p.1 • p.2)) :
    Surjective (physicalDisplacementProjection hμν hνμ mAct) := by
  intro T
  obtain ⟨d,hd⟩ := T.property
  refine ⟨⟨d,T,hd⟩,Subtype.ext (PhysicalAEAuto.ext_forward hμν hνμ _ _ ?_)⟩
  exact (physicalDisplacementProjection_forward hμν hνμ mAct ⟨d,T,hd⟩).symm.trans hd

include hμν hνμ in
omit [SecondCountableTopology G] in
theorem physicalDisplacementProjection_eq_iff (mAct : Measurable (fun p : G×X => p.1 • p.2))
    (a b : PhysicalDisplacements hμν hνμ mAct) :
    physicalDisplacementProjection hμν hνμ mAct a=physicalDisplacementProjection hμν hνμ mAct b ↔
      aeActionImage mAct a.val=aeActionImage mAct b.val := by
  rw [physicalDisplacementProjection_forward hμν hνμ mAct a,
    physicalDisplacementProjection_forward hμν hνμ mAct b]
  exact ⟨congrArg (fun p : PhysicalOrbitFullGroup hμν hνμ mAct => p.val.forward),fun h => Subtype.ext
    (PhysicalAEAuto.ext_forward hμν hνμ _ _ h)⟩

include hμν hνμ in
@[instance_reducible] def physicalOrbitalTopology (mAct : Measurable (fun p : G×X => p.1 • p.2))
    (T : TopologicalSpace (X→ₘ[ν]G)) :
    TopologicalSpace (PhysicalOrbitFullGroup hμν hνμ mAct) :=
  @TopologicalSpace.coinduced _ _ (physicalDisplacementProjection hμν hνμ mAct)
    (TopologicalSpace.induced Subtype.val T)

include hμν hνμ in
omit [SecondCountableTopology G] in
theorem physicalDisplacementProjection_openQuotient
    (mAct : Measurable (fun p : G×X => p.1 • p.2)) [T : TopologicalSpace (X→ₘ[ν]G)]
    [IsTopologicalGroup (X→ₘ[ν]G)] :
    @IsOpenQuotientMap _ _ inferInstance (physicalOrbitalTopology hμν hνμ mAct T)
      (physicalDisplacementProjection hμν hνμ mAct) := by
  let D := PhysicalDisplacements hμν hνμ mAct
  let Q := PhysicalOrbitFullGroup hμν hνμ mAct
  let q := physicalDisplacementProjection hμν hνμ mAct
  let : TopologicalSpace Q := physicalOrbitalTopology hμν hνμ mAct T
  have qq : Topology.IsQuotientMap q := ⟨⟨rfl⟩,physicalDisplacementProjection_surjective hμν hνμ mAct⟩
  apply IsOpenQuotientMap.of_isOpenMap_isQuotientMap _ qq
  intro U oU
  apply qq.isOpen_preimage.1
  apply isOpen_iff_mem_nhds.2
  intro b hb
  obtain ⟨a,ha,he⟩ := hb
  have h := (physicalDisplacementProjection_eq_iff hμν hνμ mAct a b).1 he
  let c := a.val⁻¹*b.val
  let R : (X→ₘ[ν]G)≃ₜ(X→ₘ[ν]G) := Homeomorph.mulRight c
  have hs (z : X→ₘ[ν]G) : aeActionImage mAct (R z)=aeActionImage mAct z :=
    same_ae_action_right_multiplier mAct h z
  have hs' (z : X→ₘ[ν]G) : aeActionImage mAct (R.symm z)=aeActionImage mAct z := by
    rw [← hs (R.symm z),R.apply_symm_apply]
  have hr (z : D) : ∃ a : Q, aeActionImage mAct (R z.val)=a.val.forward := ⟨
    q z,(hs z.val).trans (physicalDisplacementProjection_forward hμν hνμ mAct z)⟩
  have hr' (z : D) : ∃ a : Q, aeActionImage mAct (R.symm z.val)=a.val.forward := ⟨
    q z,(hs' z.val).trans (physicalDisplacementProjection_forward hμν hνμ mAct z)⟩
  let R' : D≃ₜD :=
    { toFun := fun z => ⟨R z.val,hr z⟩
      invFun := fun z => ⟨R.symm z.val,hr' z⟩
      left_inv := fun z => Subtype.ext (R.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (R.apply_symm_apply z.val)
      continuous_toFun := (R.continuous.comp continuous_subtype_val).subtype_mk hr
      continuous_invFun := (R.symm.continuous.comp continuous_subtype_val).subtype_mk hr' }
  have hShift : R' a=b := by
    apply Subtype.ext
    change a.val*(a.val⁻¹*b.val)=b.val
    exact mul_inv_cancel_left _ _
  apply mem_of_superset ((R'.isOpenMap U oU).mem_nhds ⟨a,ha,hShift⟩)
  rintro y ⟨z,hz,rfl⟩
  exact ⟨z,hz,(physicalDisplacementProjection_eq_iff hμν hνμ mAct z (R' z)).2
    (hs z.val).symm⟩

end OrbitalAction

#print axioms PhysicalAEAuto.group
#print axioms physicalOrbitFullSubgroup
#print axioms physicalDisplacementProjection_openQuotient
#print axioms same_ae_action_right_multiplier

section FullGroupScope
open InvariantsUniversality.Transport.Transfer
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace.PseudoMetrizableSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace G] [StandardBorelSpace X]
  [MulAction G X] [IsFiniteMeasure ν]

omit [IsTopologicalGroup G] in
/-- An automorphism belongs precisely when it moves almost every physical
point inside its original orbit. In particular the witness-displacement
presentation does not restrict the full group. -/
theorem orbitFull_membership_iff (mAct : Measurable (fun p : G×X => p.1 • p.2))
    (b : PhysicalAEAuto μ ν) :
    (∃ a : X→ₘ[ν]G, aeActionImage mAct a=b.forward) ↔
      (∀ᵐ x ∂ν, ∃ g : G, g • x=b.forward x) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ((ha ▸ aeActionImage_eq mAct a) : (b.forward:X→X)=ᵐ[ν] fun x => a x • x).mono
      (fun x hx => ⟨a x,hx.symm⟩)
  · intro h
    obtain ⟨g,mg,hg⟩ := borel_transporter_under_finite_law ν measurable_id b.forward.measurable
      mAct (V:=univ) MeasurableSet.univ
    let a : X→ₘ[ν]G := AEEqFun.mk g mg.aestronglyMeasurable
    refine ⟨a,AEEqFun.ext ?_⟩
    have ha : a =ᵐ[ν] g := AEEqFun.coeFn_mk _ _
    filter_upwards [aeActionImage_eq mAct a,ha,hg,h] with x e1 e2 e3 e4
    rw [e1,e2]
    exact (e3 (by obtain ⟨g,hg⟩ := e4; exact ⟨g,mem_univ _,hg⟩)).2

end FullGroupScope

section RealRepresentatives

include hμν hνμ in
theorem auto_from_joint_physical_maps (F H : X→X) (mF : Measurable F) (mH : Measurable H)
    (pF : Measure.map F μ=μ) (pH : Measure.map H μ=μ)
    (iv : ∀ᵐ x ∂ν, F (H x)=x ∧ H (F x)=x) :
    ∃ A : PhysicalAEAuto μ ν, (A.forward:X→X)=ᵐ[ν] F ∧ (A.inverse:X→X)=ᵐ[ν] H := by
  let a : X→ₘ[ν]X := AEEqFun.mk F mF.aestronglyMeasurable
  let b : X→ₘ[ν]X := AEEqFun.mk H mH.aestronglyMeasurable
  have eF : a =ᵐ[ν] F := AEEqFun.coeFn_mk _ _
  have eH : b =ᵐ[ν] H := AEEqFun.coeFn_mk _ _
  have ap : Measure.map a μ=μ := (Measure.map_congr (hμν.ae_le eF)).trans pF
  have bp : Measure.map b μ=μ := (Measure.map_congr (hμν.ae_le eH)).trans pH
  refine ⟨⟨a,b,ap,bp,?_,?_⟩,eF,eH⟩
  · have pf := aeAncestor_comp_ae hμν hνμ ap eH
    filter_upwards [pf,eF,iv] with x e1 e2 e3
    change b (a x)=x
    change b (a x)=H (a x) at e1
    rw [e1,e2,e3.2]
  · have ph := aeAncestor_comp_ae hμν hνμ bp eF
    filter_upwards [ph,eH,iv] with x e1 e2 e3
    change a (b x)=x
    change a (b x)=F (b x) at e1
    rw [e1,e2,e3.1]

include hμν hνμ in
omit [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem auto_maps_survive_ae_representatives (A : PhysicalAEAuto μ ν)
    {F H : X→X} (mF : Measurable F) (mH : Measurable H)
    (eF : F=ᵐ[ν](A.forward:X→X)) (eH : H=ᵐ[ν](A.inverse:X→X)) :
    Measure.map F μ=μ ∧ Measure.map H μ=μ ∧
      ∀ᵐ x ∂ν, F (H x)=x ∧ H (F x)=x := by
  have fp := (Measure.map_congr (hμν.ae_le eF)).trans A.map_forward
  have hp := (Measure.map_congr (hμν.ae_le eH)).trans A.map_inverse
  refine ⟨fp,hp,?_⟩
  have fQ : QuasiMeasurePreserving F ν ν := by
    refine ⟨mF,?_⟩
    have h := hνμ.map mF
    rw [fp] at h
    exact h.trans hμν
  have hQ : QuasiMeasurePreserving H ν ν := by
    refine ⟨mH,?_⟩
    have h := hνμ.map mH
    rw [hp] at h
    exact h.trans hμν
  have ef := eF.comp_tendsto hQ.tendsto_ae
  have eh := eH.comp_tendsto fQ.tendsto_ae
  filter_upwards [ef,eh,eF,eH,A.fwd_inv,A.inv_fwd] with x f1 h1 f2 h2 f3 h3
  change F (H x)=A.forward (H x) at f1
  change H (F x)=A.inverse (F x) at h1
  exact ⟨f1.trans ((congrArg (A.forward:X→X) h2).trans f3),
    h1.trans ((congrArg (A.inverse:X→X) f2).trans h3)⟩

end RealRepresentatives

#print axioms orbitFull_membership_iff
#print axioms PhysicalAEAuto.group

section PhysicalFiniteScore

def PhysicalAEAuto.moveEvent (a : PhysicalAEAuto μ ν) (A : Set X) : Set X :=
  (a.inverse:X→X) ⁻¹' A

noncomputable def PhysicalAEAuto.eventScore (a : PhysicalAEAuto μ ν) (A : Set X) : ℝ≥0∞ :=
  μ (a.moveEvent A ∆ A)

omit [SecondCountableTopology X] in
include hμν hνμ in
theorem PhysicalAEAuto.eventScore_compose_inv (a b : PhysicalAEAuto μ ν)
    {A : Set X} (mA : MeasurableSet A) :
    ((PhysicalAEAuto.inverseOp a).compose hμν hνμ b).eventScore A=μ (a.moveEvent A ∆ b.moveEvent A) := by
  let j := ((inverseOp a).compose hμν hνμ b)
  have hi : (j.inverse : X→X)=ᵐ[ν] (b.inverse:X→X)∘a.forward :=
    aeMapComp_eq hμν hνμ b.inverse a.forward a.map_forward
  let E := ((b.inverse:X→X) ⁻¹' A) ∆ ((a.inverse:X→X) ⁻¹' A)
  have mE : MeasurableSet E := (b.inverse.measurable mA).symmDiff (a.inverse.measurable mA)
  have hE : j.moveEvent A ∆ A =ᵐ[ν] (a.forward:X→X) ⁻¹' E := by
    filter_upwards [hi,a.inv_fwd] with x h1 h2
    apply propext
    change ((j.inverse x∈A ∧ x∉A) ∨ (x∈A ∧ j.inverse x∉A)) ↔
      ((b.inverse (a.forward x)∈A ∧ a.inverse (a.forward x)∉A) ∨
        (a.inverse (a.forward x)∈A ∧ b.inverse (a.forward x)∉A))
    change j.inverse x=b.inverse (a.forward x) at h1
    change a.inverse (a.forward x)=x at h2
    rw [h1,h2]
  have hP : MeasurePreserving (a.forward:X→X) μ μ := ⟨a.forward.measurable,a.map_forward⟩
  change μ (j.moveEvent A ∆ A) = μ _
  rw [measure_congr (hμν.ae_le hE),hP.measure_preimage mE.nullMeasurableSet]
  exact congrArg μ (symmDiff_comm _ _)

end PhysicalFiniteScore

#print axioms PhysicalAEAuto.eventScore_compose_inv
end
end InvariantsUniversality.Transport.OrbitalAlgebra

open Set Filter Function MeasureTheory Topology
open scoped ENNReal Topology symmDiff
namespace InvariantsUniversality.Transport.OrbitalFiniteTests

private theorem isMeagre_sdiff_of_eventuallyEq {K : Type*} [TopologicalSpace K]
    {A O : Set K} (h : A=ᶠ[residual K] O) : IsMeagre (O\A) := by
  change ∀ᶠ x in residual K, x∉O\A
  exact h.mono fun _ hh hx => hx.2 ((Iff.of_eq hh).2 hx.1)

private theorem invoke_pettis {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [BaireSpace K] {A : Set K} (bp : BaireMeasurableSet A) (hm : ¬IsMeagre A) :
    {g : K | ∃ a∈A, ∃ b∈A, a⁻¹*b=g}∈𝓝 (1:K) := by
  classical
  obtain ⟨O,oO,eO⟩ := bp.residualEq_isOpen
  have ho : O.Nonempty := by
    by_contra h
    apply hm
    rw [not_nonempty_iff_eq_empty.1 h] at eO
    change ∀ᶠ x in residual K, x∉A
    exact eO.mono fun x h hx => (Iff.of_eq h).1 hx
  obtain ⟨x,hx⟩ := ho
  have nv : (fun g => x*g) ⁻¹' O ∈ 𝓝 (1:K) :=
    (oO.preimage (continuous_const.mul continuous_id)).mem_nhds (by
      change x*1∈O
      simpa only [mul_one] using hx)
  apply mem_of_superset nv
  intro g hg
  let a : K≃ₜ K := Homeomorph.mulRight g
  let W := O∩a ⁻¹' O
  have oW : IsOpen W := oO.inter (oO.preimage a.continuous)
  have ww : W.Nonempty := ⟨x,hx,hg⟩
  have md : IsMeagre (O\A) := isMeagre_sdiff_of_eventuallyEq eO
  have md' : IsMeagre (a ⁻¹' (O\A)) := md.preimage_of_isOpenMap a.continuous a.isOpenMap
  by_contra hc
  have hs : W ⊆ (O\A) ∪ a ⁻¹' (O\A) := by
    intro y hy
    by_cases h : y∈A
    · refine Or.inr ⟨hy.2,fun h' => hc ⟨y,h,y*g,h',inv_mul_cancel_left _ _⟩⟩
    · exact Or.inl ⟨hy.1,h⟩
  exact not_isMeagre_of_isOpen oW ww ((md.union md').mono hs)

/-- Borel finite-set displacement scores are necessarily continuous at the
identity in a Polish orbital group. Isometry, the *literal* finite physical
sets, and separability of their measure metric suffice. -/
theorem finite_set_displacement_small_near_one {K X : Type*}
    [Group K] [TopologicalSpace K] [PolishSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) [SFinite μ]
    (B : K→Set X) (mB : ∀ g, MeasurableSet (B g)) (fB : ∀ g, μ (B g)≠∞)
    (score : K→ℝ≥0∞) (mScore : Measurable score)
    (eqScore : ∀ a b, score (a⁻¹*b)=μ (B a ∆ B b))
    {ε : ℝ} (ep : 0<ε) :
    {g | score g<ENNReal.ofReal ε}∈𝓝 (1:K) := by
  classical
  obtain ⟨C,cC,hC⟩ := exists_countable_measureDense μ
  let I := {s : C // ∃ g : K, μ (B g ∆ s.val)<ENNReal.ofReal (ε/4)}
  let : Countable C := cC.to_subtype
  let center (i : I) := i.property.choose
  let E (i : I) : Set K := {g | score ((center i)⁻¹*g)<ENNReal.ofReal (ε/2)}
  have mE (i : I) : MeasurableSet (E i) :=
    measurableSet_lt (mScore.comp (measurable_const.mul measurable_id)) measurable_const
  have hCover : (⋃ i, E i)=univ := eq_univ_of_forall fun g => by
    obtain ⟨s,hs,hsmall⟩ := hC.approx (B g) (mB g) (fB g) (ε/4) (by linarith)
    let i : I := ⟨⟨s,hs⟩,g,hsmall⟩
    apply mem_iUnion.2
    refine ⟨i,?_⟩
    change score ((center i)⁻¹*g)<ENNReal.ofReal (ε/2)
    rw [eqScore,← add_halves (ε/2),ENNReal.ofReal_add (by linarith : 0≤ε/2/2) (by linarith)]
    apply (measure_symmDiff_le _ s _).trans_lt
    rw [symmDiff_comm s (B g)]
    have hh : μ (B (center i) ∆ s)<ENNReal.ofReal (ε/4) := i.property.choose_spec
    rw [show ε/2/2=ε/4 by ring]
    exact ENNReal.add_lt_add hh hsmall
  have hE : ∃ i : I, ¬IsMeagre (E i) := by
    by_contra h
    push Not at h
    have hu := isMeagre_iUnion h
    rw [hCover] at hu
    exact not_isMeagre_of_isOpen isOpen_univ ⟨1,mem_univ _⟩ hu
  obtain ⟨i,hi⟩ := hE
  apply mem_of_superset (invoke_pettis (mE i).baireMeasurableSet hi)
  rintro g ⟨a,ha,b,hb,rfl⟩
  change score (a⁻¹*b)<ENNReal.ofReal ε
  rw [eqScore,← add_halves ε,ENNReal.ofReal_add (by linarith : 0≤ε/2) (by linarith)]
  apply (measure_symmDiff_le _ (B (center i)) _).trans_lt
  rw [symmDiff_comm (B a)]
  change score ((center i)⁻¹*a)<ENNReal.ofReal (ε/2) at ha
  change score ((center i)⁻¹*b)<ENNReal.ofReal (ε/2) at hb
  rw [eqScore] at ha hb
  exact ENNReal.add_lt_add ha hb

#print axioms finite_set_displacement_small_near_one
end InvariantsUniversality.Transport.OrbitalFiniteTests

namespace InvariantsUniversality.Transport.OrbitalAlgebra
open Set Filter Function Topology MeasureTheory
open scoped ENNReal symmDiff MeasureTheory Topology
open InvariantsUniversality.Transport.OrbitalBorelTests
open InvariantsUniversality.Transport.DisplacementTopology
noncomputable section
section BorelScores

variable {G X : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [MulAction G X] {μ ν : Measure X} [SigmaFinite μ] [IsFiniteMeasure ν]
  (hμν : μ≪ν) (hνμ : ν≪μ) (mAct : Measurable (fun p : G×X => p.1 • p.2))

omit [SecondCountableTopology G] [IsFiniteMeasure ν] in
set_option maxHeartbeats 6500000 in
theorem measurable_exact_orbital_event_score
    (T : PhysicalLZeroTopology (Y:=G) ν)
    (E : (X→ₘ[ν]G)×X→G)
    (mE : @Measurable _ _ ((@borel _ T.topology).prod ‹MeasurableSpace X›) _ E)
    (eE : ∀ q, (fun x => E (q,x))=ᵐ[ν]q)
    (hPol : @PolishSpace _ (physicalOrbitalTopology hμν hνμ mAct T.topology))
    {A : Set X} (mA : MeasurableSet A) :
    @Measurable _ _ (@borel _ (physicalOrbitalTopology hμν hνμ mAct T.topology)) _
      (fun q : PhysicalOrbitFullGroup hμν hνμ mAct => q.val.eventScore A) := by
  let M := X→ₘ[ν]G
  let Q := PhysicalOrbitFullGroup hμν hνμ mAct
  let D := PhysicalDisplacements hμν hνμ mAct
  let : Group (PhysicalAEAuto μ ν) := PhysicalAEAuto.group hμν hνμ
  let : TopologicalSpace M := T.topology
  let : PolishSpace M := T.polish
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : TopologicalSpace Q := physicalOrbitalTopology hμν hνμ mAct T.topology
  let : PolishSpace Q := hPol
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let F (p : (M×M)×X) : X := E (p.1.1,p.2) • p.2
  let H (p : (M×M)×X) : X := E (p.1.2,p.2) • p.2
  have mF : Measurable F := mAct.comp ((mE.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_snd)
  have mH : Measurable H := mAct.comp ((mE.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_snd)
  let W : Set (M×M) := {p | Measure.map (F∘Prod.mk p) μ=μ} ∩
    {p | Measure.map (H∘Prod.mk p) μ=μ} ∩
    {p | ∀ᵐ x ∂μ, F (p,H (p,x))=x ∧ H (p,F (p,x))=x}
  have mW : MeasurableSet W := ((measurableSet_action_preserving μ mF).inter
    (measurableSet_action_preserving μ mH)).inter (measurableSet_action_inverse μ mF mH)
  let : StandardBorelSpace W := mW.standardBorel
  have hPhys (a : M) : (aeActionImage mAct a : X→X)=ᵐ[ν] fun x => E (a,x) • x :=
    (aeActionImage_eq mAct a).trans ((eE a).mono fun x hx => congrArg (fun g : G => g • x) hx.symm)
  have wAuto (w : W) : ∃ A : PhysicalAEAuto μ ν,
      aeActionImage mAct w.val.1=A.forward ∧ (A.inverse:X→X)=ᵐ[ν] H∘Prod.mk w.val := by
    have e1 : (aeActionImage mAct w.val.1 : X→X)=ᵐ[ν] F∘Prod.mk w.val := hPhys w.val.1
    obtain ⟨a,ha,hb⟩ := auto_from_joint_physical_maps hμν hνμ (F∘Prod.mk w.val) (H∘Prod.mk w.val)
      (mF.comp measurable_prodMk_left) (mH.comp measurable_prodMk_left)
      w.property.1.1 w.property.1.2 (hνμ.ae_le w.property.2)
    exact ⟨a,AEEqFun.ext (e1.trans ha.symm),hb⟩
  have wDomain (w : W) : ∃ A : Q, aeActionImage mAct w.val.1=A.val.forward := by
    obtain ⟨a,ha,hb⟩ := wAuto w
    exact ⟨⟨a,w.val.1,ha⟩,ha⟩
  let j (w : W) : D := ⟨w.val.1,wDomain w⟩
  let q := physicalDisplacementProjection hμν hνμ mAct
  let k := q∘j
  have cJ : Continuous j := (continuous_fst.comp continuous_subtype_val).subtype_mk wDomain
  have qQ : Topology.IsQuotientMap q :=
    ⟨⟨rfl⟩,physicalDisplacementProjection_surjective hμν hνμ mAct⟩
  have cK : Continuous k := qQ.continuous.comp cJ
  have sK : Surjective k := by
    intro a
    obtain ⟨d,hd⟩ := a.property
    obtain ⟨d',hd'⟩ := (physicalOrbitFullSubgroup hμν hνμ mAct).inv_mem a.property
    let p : M×M := (d,d')
    have eF : F∘Prod.mk p=ᵐ[ν](a.val.forward:X→X) := (hPhys d).symm.trans
      (show (aeActionImage mAct d : X→X)=ᵐ[ν](a.val.forward:X→X) from
        EventuallyEq.of_eq (congrArg (fun f : X→ₘ[ν]X => (f:X→X)) hd))
    have eH : H∘Prod.mk p=ᵐ[ν](a.val.inverse:X→X) := (hPhys d').symm.trans
      (show (aeActionImage mAct d' : X→X)=ᵐ[ν](a.val.inverse:X→X) from
        EventuallyEq.of_eq (congrArg (fun f : X→ₘ[ν]X => (f:X→X)) hd'))
    obtain ⟨fP,hP,iv⟩ := auto_maps_survive_ae_representatives hμν hνμ a.val
      (mF.comp measurable_prodMk_left) (mH.comp measurable_prodMk_left) eF eH
    let w : W := ⟨p,⟨fP,hP⟩,hμν.ae_le iv⟩
    refine ⟨w,Subtype.ext (PhysicalAEAuto.ext_forward hμν hνμ _ _ ?_)⟩
    exact (physicalDisplacementProjection_forward hμν hνμ mAct (j w)).symm.trans hd
  apply (Measurable.measurable_comp_iff_of_surjective cK.measurable sK).1
  have mm := (measurable_action_finite_set_displacement μ mH mA).comp
    (measurable_subtype_coe : Measurable (Subtype.val : W→M×M))
  convert mm using 1
  funext w
  obtain ⟨a,ha,hb⟩ := wAuto w
  have hEq : (k w).val=a := PhysicalAEAuto.ext_forward hμν hνμ _ _
    ((physicalDisplacementProjection_forward hμν hνμ mAct (j w)).symm.trans ha)
  change (k w).val.eventScore A = μ (((H∘Prod.mk w.val) ⁻¹' A) ∆ A)
  rw [hEq]
  apply measure_congr
  have he := hμν.ae_le hb
  filter_upwards [he] with x hx
  apply propext
  change x∈(((a.inverse:X→X) ⁻¹' A) ∆ A) ↔ _
  simp only [mem_symmDiff,mem_preimage,hx,Function.comp_apply]

end BorelScores
#print axioms measurable_exact_orbital_event_score
end
end InvariantsUniversality.Transport.OrbitalAlgebra

namespace InvariantsUniversality.Transport.OrbitalAlgebra
open Set Filter Function MeasureTheory Topology
open scoped ENNReal symmDiff MeasureTheory Topology
open InvariantsUniversality.Transport.DisplacementTopology
open InvariantsUniversality.Transport.OrbitalFiniteTests
open InvariantsUniversality.Transport.LocalCrossing
open InvariantsUniversality.Transport.Transfer
noncomputable section

variable {G X : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace G]
  [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [MulAction G X] {μ ν : Measure X} [SigmaFinite μ] [IsFiniteMeasure ν]
  (hμν : μ≪ν) (hνμ : ν≪μ) (mAct : Measurable (fun p : G×X => p.1 • p.2))

set_option maxHeartbeats 10000000 in
theorem orbital_polish_implies_local_involution_vanishing
    (T : PhysicalLZeroTopology (Y:=G) ν)
    (E : (X→ₘ[ν]G)×X→G)
    (mE : @Measurable _ _ ((@borel _ T.topology).prod ‹MeasurableSpace X›) _ E)
    (eE : ∀ q, (fun x => E (q,x))=ᵐ[ν]q)
    (hPol : @PolishSpace _ (physicalOrbitalTopology hμν hνμ mAct T.topology))
    (hTop : @IsTopologicalGroup _ (physicalOrbitalTopology hμν hνμ mAct T.topology) _) :
    HasVanishingInvolutionCrossing (G:=G) μ := by
  classical
  let M := X→ₘ[ν]G
  let Q := PhysicalOrbitFullGroup hμν hνμ mAct
  let D := PhysicalDisplacements hμν hνμ mAct
  let : TopologicalSpace M := T.topology
  let : PolishSpace M := T.polish
  let : IsTopologicalGroup M := physical_LZero_isTopologicalGroup ν T
  let : TopologicalSpace Q := physicalOrbitalTopology hμν hνμ mAct T.topology
  let : PolishSpace Q := hPol
  let : IsTopologicalGroup Q := hTop
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let q := physicalDisplacementProjection hμν hνμ mAct
  have cQ : Continuous q := (physicalDisplacementProjection_openQuotient hμν hνμ mAct).continuous
  have ei : aeActionImage mAct (1:M)=(1:Q).val.forward := by
    apply AEEqFun.ext
    change (aeActionImage mAct (1:M):X→X)=ᵐ[ν](aeIdentity ν:X→X)
    filter_upwards [aeActionImage_eq mAct (1:M),
      AEEqFun.coeFn_one (α:=X) (β:=G) (μ:=ν),aeIdentity_eq ν] with x h1 h2 h3
    change (1:M) x=1 at h2
    rw [h1,h2,one_smul]
    exact h3.symm
  let iD : D := ⟨1,1,ei⟩
  have qi : q iD=1 := by
    apply Subtype.ext
    apply PhysicalAEAuto.ext_forward hμν hνμ
    exact (physicalDisplacementProjection_forward hμν hνμ mAct iD).symm.trans ei
  intro A mA fA ε ep
  let S (a : Q) := a.val.eventScore A
  let B (a : Q) := a.val.moveEvent A
  have mB (a : Q) : MeasurableSet (B a) := a.val.inverse.measurable mA
  have fB (a : Q) : μ (B a)≠∞ := by
    have p : MeasurePreserving a.val.inverse μ μ := ⟨a.val.inverse.measurable,a.val.map_inverse⟩
    change μ ((a.val.inverse:X→X) ⁻¹' A)≠∞
    rwa [p.measure_preimage mA.nullMeasurableSet]
  have Smeas : Measurable S := measurable_exact_orbital_event_score hμν hνμ mAct T E mE eE hPol mA
  have Seq (a b : Q) : S (a⁻¹*b)=μ (B a ∆ B b) :=
    PhysicalAEAuto.eventScore_compose_inv hμν hνμ a.val b.val mA
  have hN := finite_set_displacement_small_near_one μ B mB fB S Smeas Seq ep
  have hD : {d : D | S (q d)<ENNReal.ofReal ε}∈𝓝 iD := by
    exact cQ.continuousAt.preimage_mem_nhds (qi.symm ▸ hN)
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have rp (n : ℕ) : 0<r n := by dsimp [r]; positivity
  have rt : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have oneLarge : ∃ n : ℕ, ∀ d : D,
      (∀ᵐ x ∂ν, dist (d.val x) 1<r n) → S (q d)<ENNReal.ofReal ε := by
    by_contra! hf
    choose d hd hsmall using hf
    have ht : Tendsto (fun n => (d n).val) atTop (𝓝 (1:M)) := by
      apply (T.exactSequence _ _).2
      rw [tendstoInMeasure_iff_dist]
      intro δ dp
      have hn : ∀ᶠ n in atTop, r n<δ := rt.eventually (gt_mem_nhds dp)
      have he : (fun n => ν {x | δ≤dist ((d n).val x) ((1:M) x)})=ᶠ[atTop] fun _ => (0:ℝ≥0∞) := by
        filter_upwards [hn] with n hlt
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [hd n,AEEqFun.coeFn_one (α:=X) (β:=G) (μ:=ν)] with x hx h1
        exact not_le_of_gt (show dist ((d n).val x) ((1:M) x)<δ from
          (show dist ((d n).val x) ((1:M) x)=dist ((d n).val x) 1 from congrArg (dist ((d n).val x)) h1)
            ▸ hx.trans hlt)
      exact tendsto_const_nhds.congr' he.symm
    have hsub : Tendsto d atTop (𝓝 iD) := IsInducing.subtypeVal.tendsto_nhds_iff.2 ht
    obtain ⟨n,hn⟩ := (hsub.eventually hD).exists
    exact (not_lt_of_ge (hsmall n)) hn
  obtain ⟨n,hn⟩ := oneLarge
  let V := Metric.ball (1:G) (r n)
  let U := V∩V⁻¹
  have vOpen : IsOpen V := Metric.isOpen_ball
  have eV : (1:G)∈V := Metric.mem_ball_self (rp n)
  refine ⟨U,vOpen.inter vOpen.inv,⟨eV, by change (1:G)⁻¹∈V; rwa [inv_one]⟩,
    fun g hg => ⟨hg.2,by change g⁻¹⁻¹∈V; simpa only [inv_inv] using hg.1⟩,?_⟩
  apply iSup_le
  intro s
  obtain ⟨g,mg,good⟩ := borel_transporter_under_finite_law ν measurable_id s.pmp.measurable mAct
    (V:=(univ:Set X) ×ˢ U) (MeasurableSet.univ.prod ((vOpen.inter vOpen.inv).measurableSet))
  have eg : ∀ᵐ x ∂ν, g x∈U ∧ g x • x=s.run x := by
    filter_upwards [good,hνμ.ae_le s.localAE] with x hg hx
    obtain ⟨a,ha,he⟩ := hx
    exact ⟨(hg ⟨a,⟨mem_univ _,ha⟩,he⟩).1.2,(hg ⟨a,⟨mem_univ _,ha⟩,he⟩).2⟩
  let b : M := AEEqFun.mk g mg.aestronglyMeasurable
  have bG : (b:X→G)=ᵐ[ν]g := AEEqFun.coeFn_mk _ _
  have me : ∀ᵐ x ∂ν,s.run (s.run x)=x ∧ s.run (s.run x)=x :=
    (show ∀ᵐ x ∂ν,s.run (s.run x)=x from hνμ.ae_le s.involutiveAE).mono fun _ h => ⟨h,h⟩
  obtain ⟨c,hc,hci⟩ := auto_from_joint_physical_maps hμν hνμ s.run s.run
    s.pmp.measurable s.pmp.measurable s.pmp.map_eq s.pmp.map_eq me
  have eBC : aeActionImage mAct b=c.forward := by
    apply AEEqFun.ext
    filter_upwards [aeActionImage_eq mAct b,bG,eg,hc] with x ha hb hd he
    rw [ha,hb,hd.2,he]
  let C : Q := ⟨c,b,eBC⟩
  let d : D := ⟨b,C,eBC⟩
  have eC : q d=C := by
    apply Subtype.ext
    apply PhysicalAEAuto.ext_forward hμν hνμ
    exact (physicalDisplacementProjection_forward hμν hνμ mAct d).symm.trans eBC
  have dClose : ∀ᵐ x ∂ν, dist (d.val x) 1<r n := by
    filter_upwards [bG,eg] with x hh hh'
    change dist (b x) 1<r n
    rw [hh]
    exact hh'.1.1
  have hfin := hn d dClose
  rw [eC] at hfin
  apply le_of_lt
  apply lt_of_le_of_lt _ hfin
  have hEq : c.moveEvent A =ᵐ[μ] s.run ⁻¹' A := (show (c.inverse : X→X)=ᵐ[μ] s.run from hμν.ae_le hci).mono fun x h =>
    propext (by change _∈A ↔ _∈A; rw [h])
  change μ {x | x∈A ∧ s.run x∉A} ≤ μ (c.moveEvent A ∆ A)
  have heq' : c.moveEvent A ∆ A =ᵐ[μ] (s.run ⁻¹' A) ∆ A := by
    filter_upwards [hEq] with x h
    have hh : (x∈c.moveEvent A) = (x∈s.run ⁻¹' A) := h
    rw [propext mem_symmDiff,propext mem_symmDiff,hh]
  rw [measure_congr heq']
  apply measure_mono
  intro x hx
  exact Or.inr hx

#print axioms orbital_polish_implies_local_involution_vanishing
end
end InvariantsUniversality.Transport.OrbitalAlgebra

public section
open scoped ENNReal BigOperators Classical Topology
open Set Filter MeasureTheory TopologicalSpace Metric
namespace InvariantsUniversality.Transport.OrbitalComposition
namespace LusinRead
variable {Z W : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace W] [SecondCountableTopology W] [MeasurableSpace W] [OpensMeasurableSpace W]

/-- Pointwise Lusin restriction for a measurable map: there is a compact
set of arbitrarily small complementary measure, without a boundedness
assumption or altering the map on any null set. -/
theorem exists_compact_continuousOn_measure_compl_lt
    (μ : Measure Z) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (f : Z → W) (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Z, IsCompact K ∧ ContinuousOn f K ∧ μ Kᶜ < ε := by
  let A : Set (Set W) := insert univ (countableBasis W)
  let B := ↥A
  have : Countable B := ((countable_countableBasis W).insert _).to_subtype
  let b₀ : B := ⟨univ,mem_insert univ (countableBasis W)⟩
  obtain ⟨e,he,hes⟩ := ENNReal.exists_pos_sum_of_countable' hε (B × Bool)
  let E (j : B × Bool) : Set Z :=
    if j.2 then f ⁻¹' j.1.val else (f ⁻¹' j.1.val)ᶜ
  have hE (j : B × Bool) : MeasurableSet (E j) := by
    have ho : IsOpen j.1.val := by
      rcases mem_insert_iff.mp j.1.property with h | h
      · rw [h]
        exact isOpen_univ
      · exact (isBasis_countableBasis W).isOpen h
    have hm : MeasurableSet (f ⁻¹' j.1.val) := hf ho.measurableSet
    dsimp [E]
    split <;> first | exact hm | exact hm.compl
  have hL (j : B × Bool) :
      ∃ L : Set Z, L ⊆ E j ∧ IsCompact L ∧ μ (E j \ L) < e j :=
    (hE j).exists_isCompact_sdiff_lt (measure_ne_top μ _) (ne_of_gt (he j))
  choose L hsub hLc hmass using hL
  let U (j : B) := L (j,true) ∪ L (j,false)
  have hU (j : B) : IsCompact (U j) := (hLc (j,true)).union (hLc (j,false))
  let K : Set Z := ⋂ j, U j
  have hKc : IsCompact K :=
    (hU b₀).of_isClosed_subset (isClosed_iInter fun j => (hU j).isClosed) (iInter_subset U b₀)
  have hKmass : μ Kᶜ < ε := by
    have hcov : Kᶜ ⊆ ⋃ j : B × Bool, E j \ L j := by
      intro x hx
      have hn : ¬ ∀ j, x ∈ U j := fun H => hx (mem_iInter.mpr H)
      obtain ⟨j,hj⟩ := not_forall.mp hn
      by_cases h : x ∈ f ⁻¹' j.val
      · refine mem_iUnion.mpr ⟨(j,true),?_,fun ha => hj (Or.inl ha)⟩
        simpa [E] using h
      · refine mem_iUnion.mpr ⟨(j,false),?_,fun ha => hj (Or.inr ha)⟩
        simpa [E] using h
    exact ((measure_mono hcov).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun j => (hmass j).le))).trans_lt hes
  refine ⟨K,hKc,(isBasis_countableBasis W).continuousOn_iff.mpr ?_,hKmass⟩
  intro C hC
  let j : B := ⟨C,mem_insert_of_mem _ hC⟩
  have ht : L (j,true) ⊆ f ⁻¹' C := by
    simpa [E,j] using hsub (j,true)
  have hh : L (j,false) ⊆ (f ⁻¹' C)ᶜ := by
    simpa [E,j] using hsub (j,false)
  refine ⟨(L (j,false))ᶜ,(hLc (j,false)).isClosed.isOpen_compl,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨fun h => hh h hx.1,hx.2⟩
  · intro hx
    rcases mem_iInter.mp hx.2 j with hx' | hx'
    · exact ⟨ht hx',hx.2⟩
    · exact (hx.1 hx').elim

end LusinRead

section Moving
variable {X Y W : Type*} [MeasurableSpace X]
  [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
  (ν : Measure X) [IsFiniteMeasure ν]
  (μ : Measure Y) [IsLocallyFiniteMeasure μ]
  {f : ℕ→X→Y} {g : X→Y} {a : ℕ→Y→W} {b : Y→W}

omit [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [BorelSpace Y] [IsFiniteMeasure ν] [IsLocallyFiniteMeasure μ] in
private theorem sublaw_preimage_bound {t : X→Y} (mt : Measurable t)
    (hT : Measure.map t ν≤μ) {S : Set Y} (mS : MeasurableSet S) :
    ν (t ⁻¹' S)≤μ S := by
  rw [← Measure.map_apply mt mS]
  exact hT S

theorem measure_compact_moving_budget (mF : ∀ n,Measurable (f n)) (mG : Measurable g)
    (hF : ∀ n, Measure.map (f n) ν≤μ) (hG : Measure.map g ν≤μ)
    (tF : TendstoInMeasure ν f atTop g)
    (tA : ∀ O : Set Y, MeasurableSet O → μ O<∞ → TendstoInMeasure (μ.restrict O) a atTop b)
    (mA : ∀ n, Measurable (a n)) (mB : Measurable b) :
    TendstoInMeasure ν (fun n => a n∘f n) atTop (b∘g) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε ep
  rw [ENNReal.tendsto_atTop_zero]
  intro η hp
  let δ := η / 5
  have dp : δ≠0 := (ENNReal.div_pos hp.ne' (by norm_num)).ne'
  let θ := ν.map g
  let : IsFiniteMeasure θ := inferInstance
  let : Measure.InnerRegular θ := inferInstance
  obtain ⟨K,kU,kK,sk⟩ := (MeasurableSet.univ : MeasurableSet (univ : Set Y)).exists_isCompact_sdiff_lt
    (μ:=θ) (measure_ne_top _ _) dp
  have kSmall : ν (g ⁻¹' Kᶜ)<δ := by
    rw [← Measure.map_apply mG kK.isClosed.measurableSet.compl]
    change θ Kᶜ<δ
    rwa [compl_eq_univ_sdiff]
  obtain ⟨O,hKO,oO,fO⟩ := kK.exists_open_superset_measure_lt_top μ
  obtain ⟨s,sp,hs⟩ := kK.exists_thickening_subset_open oO hKO
  let : IsFiniteMeasure (μ.restrict O) := ⟨by rw [Measure.restrict_apply_univ]; exact fO⟩
  let : SigmaFinite (μ.restrict O) := inferInstance
  let : Measure.InnerRegular (μ.restrict O) := inferInstance
  obtain ⟨L,kL,cL,hL⟩ := LusinRead.exists_compact_continuousOn_measure_compl_lt
    (μ.restrict O) b mB dp
  have hLO : μ (O\L)<δ := by
    rw [Measure.restrict_apply kL.isClosed.measurableSet.compl,inter_comm] at hL
    exact hL
  obtain ⟨r,rp,hr⟩ := Metric.uniformContinuousOn_iff.1 (kL.uniformContinuousOn_of_continuous cL)
    (ε/2) (by linarith)
  let F1 : Set X := g ⁻¹' Kᶜ
  let F2 (n : ℕ) : Set X := {x | min s r≤dist (f n x) (g x)}
  let F3 : Set X := g ⁻¹' (O\L)
  let F4 (n : ℕ) : Set X := (f n) ⁻¹' (O\L)
  let F5 (n : ℕ) : Set X := (f n) ⁻¹' (O∩{y | ε/2≤dist (a n y) (b y)})
  have h1 : ν F1≤δ := kSmall.le
  have h2 := (ENNReal.tendsto_atTop_zero.1
    ((tendstoInMeasure_iff_dist.1 tF) (min s r) (lt_min sp rp))) δ dp.bot_lt
  have h3 : ν F3≤δ :=
    (sublaw_preimage_bound ν μ mG hG (oO.measurableSet.diff kL.isClosed.measurableSet)).trans hLO.le
  have h4 (n : ℕ) : ν (F4 n)≤δ :=
    (sublaw_preimage_bound ν μ (mF n) (hF n) (oO.measurableSet.diff kL.isClosed.measurableSet)).trans hLO.le
  have h5 := (ENNReal.tendsto_atTop_zero.1
    ((tendstoInMeasure_iff_dist.1 (tA O oO.measurableSet fO)) (ε/2) (by linarith))) δ dp.bot_lt
  obtain ⟨N,hN⟩ := h2
  obtain ⟨M,hM⟩ := h5
  refine ⟨max N M,fun n hn => ?_⟩
  have h5' : ν (F5 n)≤δ := by
    let R : Set Y := {y | ε/2≤dist (a n y) (b y)}
    have mr : MeasurableSet R := measurableSet_le measurable_const ((mA n).dist mB)
    have hh := hM n ((le_max_right N M).trans hn)
    change (μ.restrict O) R≤δ at hh
    rw [Measure.restrict_apply mr,inter_comm] at hh
    exact (sublaw_preimage_bound ν μ (mF n) (hF n) (oO.measurableSet.inter mr)).trans hh
  have hCov : {x | ε≤dist ((a n∘f n) x) ((b∘g) x)}⊆F1 ∪ F2 n ∪ F3 ∪ F4 n ∪ F5 n := by
    intro x hx
    by_contra hh
    simp only [mem_union,not_or] at hh
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hh
    have gxK : g x∈K := by simpa only [F1,mem_preimage,mem_compl_iff,not_not] using h1
    have dxy : dist (f n x) (g x)<min s r := lt_of_not_ge h2
    have fxO : f n x∈O := hs (mem_thickening_iff.2 ⟨g x,gxK,dxy.trans_le (min_le_left _ _)⟩)
    have fxL : f n x∈L := by by_contra h; exact h4 ⟨fxO,h⟩
    have gxL : g x∈L := by by_contra h; exact h3 ⟨hKO gxK,h⟩
    have hA : dist (a n (f n x)) (b (f n x))<ε/2 :=
      lt_of_not_ge (fun h => h5 ⟨fxO,h⟩)
    have hB : dist (b (f n x)) (b (g x))<ε/2 :=
      hr _ fxL _ gxL (dxy.trans_le (min_le_right _ _))
    exact (not_lt_of_ge hx) ((dist_triangle _ (b (f n x)) _).trans_lt
      ((add_lt_add hA hB).trans_le (by linarith)))
  have h2' : ν (F2 n)≤δ := hN n ((le_max_left N M).trans hn)
  apply (measure_mono hCov).trans
  calc
    ν (F1∪F2 n∪F3∪F4 n∪F5 n)≤ν (F1∪F2 n∪F3∪F4 n)+ν (F5 n) := measure_union_le _ _
    _ ≤ (ν (F1∪F2 n∪F3)+ν (F4 n))+ν (F5 n) := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ ((ν (F1∪F2 n)+ν F3)+ν (F4 n))+ν (F5 n) := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
    _ ≤ (((ν F1+ν (F2 n))+ν F3)+ν (F4 n))+ν (F5 n) := by gcongr; exact measure_union_le _ _
    _ ≤ δ+δ+δ+δ+δ := add_le_add (add_le_add (add_le_add (add_le_add h1 h2') h3) (h4 n)) h5'
    _ = η := by
      rw [show δ+δ+δ+δ+δ=δ*5 by ring]
      exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)


end Moving

section FiniteReference
variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {law ρ : Measure X} [SigmaFinite law] [IsFiniteMeasure ρ]

private theorem transfer_probability_convergence {ν μ : Measure X} [IsFiniteMeasure μ] (h : μ≪ν)
    {a : ℕ→X→Y} {b : X→Y} (ma : ∀ n, Measurable (a n)) (ht : TendstoInMeasure ν a atTop b) :
    TendstoInMeasure μ a atTop b := by
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n => (ma n).aestronglyMeasurable)).2 ?_
  intro ns hns
  obtain ⟨ms,hms,ha⟩ := (ht.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms,hms,h.ae_le ha⟩

private theorem probability_convergence_via_finite_pieces (hρ : ρ≪law)
    {a : ℕ→X→Y} {b : X→Y} (ma : ∀ n, Measurable (a n)) (mb : Measurable b)
    (ht : ∀ K : Set X, MeasurableSet K → law K<∞ → TendstoInMeasure (law.restrict K) a atTop b) :
    TendstoInMeasure ρ a atTop b := by
  let C (j : ℕ) := spanningSets law j
  have mC (j : ℕ) : MeasurableSet (C j) := measurableSet_spanningSets law j
  have iC : ⋂ j, (C j)ᶜ=∅ := by rw [← compl_iUnion,iUnion_spanningSets,compl_univ]
  have hTail : Tendsto (fun j => ρ (C j)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ:=ρ)
      (s:=fun j => (C j)ᶜ) (fun j => (mC j).compl.nullMeasurableSet)
      (fun _ _ h => compl_subset_compl.2 (monotone_spanningSets law h)) ⟨0,measure_ne_top _ _⟩
    rwa [iC,measure_empty] at h
  rw [tendstoInMeasure_iff_dist]
  intro ε ep
  rw [ENNReal.tendsto_atTop_zero]
  intro η hp
  let δ := η/2
  have hp' : 0<δ := ENNReal.div_pos hp.ne' (by norm_num)
  obtain ⟨j,hj⟩ := ENNReal.tendsto_atTop_zero.1 hTail δ hp'
  have hh : TendstoInMeasure (ρ.restrict (C j)) a atTop b :=
    transfer_probability_convergence (hρ.restrict (C j)) ma (ht _ (mC j) (measure_spanningSets_lt_top law j))
  obtain ⟨N,hN⟩ := ENNReal.tendsto_atTop_zero.1 ((tendstoInMeasure_iff_dist.1 hh) ε ep) δ hp'
  refine ⟨N,fun n hn => ?_⟩
  let D := {x | ε≤ dist (a n x) (b x)}
  have md : MeasurableSet D := measurableSet_le measurable_const ((ma n).dist mb)
  have he : D=(D∩C j)∪(D∩(C j)ᶜ) := by rw [← inter_union_distrib_left,union_compl_self,inter_univ]
  have hle : ρ (D∩C j)≤δ := by rw [← Measure.restrict_apply md]; exact hN n hn
  have hle' : ρ (D∩(C j)ᶜ)≤δ := (measure_mono inter_subset_right).trans (hj j le_rfl)
  change ρ D≤η
  calc
    ρ D ≤ ρ (D∩C j)+ρ (D∩(C j)ᶜ) := by
      conv_lhs => rw [he]
      exact measure_union_le (μ:=ρ) (D∩C j) (D∩(C j)ᶜ)
    _ ≤ δ+δ := add_le_add hle hle'
    _ = η := ENNReal.add_halves _

end FiniteReference

section MovingComposition
variable {X Y Z : Type*} [MeasurableSpace X]
  [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  {law ρ : Measure X} [SigmaFinite law] [IsFiniteMeasure ρ]
  {μ τ : Measure Y} [IsLocallyFiniteMeasure μ] [IsFiniteMeasure τ]

omit [IsFiniteMeasure τ] in
/-- Exact composition in the two finite probability references under
a true σ-finite locally finite destination budget. The moving maps
may distribute all their mass arbitrarily, as long as the domination
is against the original, fixed physical law. -/
theorem tendstoInMeasure_moving_composition (hlaw : law≪ρ) (hρ : ρ≪law) (hτ : μ≪τ)
    {f : ℕ→X→Y} {g : X→Y} {a : ℕ→Y→Z} {b : Y→Z}
    (mF : ∀ n,Measurable (f n)) (mG : Measurable g)
    (hF : ∀ n,Measure.map (f n) law≤μ) (hG : Measure.map g law≤μ)
    (tF : TendstoInMeasure ρ f atTop g)
    (mA : ∀ n,Measurable (a n)) (mB : Measurable b)
    (tA : TendstoInMeasure τ a atTop b) :
    TendstoInMeasure ρ (fun n => a n∘f n) atTop (b∘g) := by
  apply probability_convergence_via_finite_pieces hρ (fun n => (mA n).comp (mF n)) (mB.comp mG)
  intro K _ kf
  let : IsFiniteMeasure (law.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact kf⟩
  apply measure_compact_moving_budget (law.restrict K) μ mF mG
  · intro n
    exact (Measure.map_mono Measure.restrict_le_self (mF n)).trans (hF n)
  · exact (Measure.map_mono Measure.restrict_le_self mG).trans hG
  · exact transfer_probability_convergence ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hlaw) mF tF
  · intro O _ ofn
    let : IsFiniteMeasure (μ.restrict O) := ⟨by rw [Measure.restrict_apply_univ]; exact ofn⟩
    exact transfer_probability_convergence ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hτ) mA tA
  · exact mA
  · exact mB

end MovingComposition

#print axioms tendstoInMeasure_moving_composition
#print axioms measure_compact_moving_budget

section InverseStability
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [SigmaFinite μ] [IsLocallyFiniteMeasure μ] [IsFiniteMeasure ν]
  (hμν : μ≪ν) (hνμ : ν≪μ)
  {F R : ℕ→X→X} {f r : X→X}

omit [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [BorelSpace X] [SigmaFinite μ] [IsLocallyFiniteMeasure μ] in
private theorem pair_equal_mass_sdiff (A B : Set X) (mA : MeasurableSet A) (mB : MeasurableSet B)
    (he : μ A=μ B) (hf : μ B≠∞) : μ (A\B)=μ (B\A) := by
  have ha := measure_sdiff_add_inter (μ:=μ) A mB
  have hb := measure_sdiff_add_inter (μ:=μ) B mA
  rw [inter_comm B A] at hb
  exact ENNReal.add_left_inj (ne_top_of_le_ne_top hf (measure_mono (inter_subset_right : A∩B⊆B))) |>.1
    (ha.trans (he.trans hb.symm))

include hμν hνμ in
set_option maxHeartbeats 6500000 in
/-- The inverse coordinate on actual σ-finite automorphisms is continuous
once forward maps converge in probability to an actual automorphism, under
local finiteness on a compatible locally compact Polish realization. -/
theorem tendstoInMeasure_inverses_of_forward
    (pF : ∀ n, MeasurePreserving (F n) μ μ) (pR : ∀ n, MeasurePreserving (R n) μ μ)
    (pf : MeasurePreserving f μ μ) (pr : MeasurePreserving r μ μ)
    (iF : ∀ n, R n∘F n=ᵐ[μ] id) (ifwd : r∘f=ᵐ[μ] id)
    (hF : TendstoInMeasure ν F atTop f) :
    TendstoInMeasure ν R atTop r := by
  let sq (n : ℕ) : X→X := r∘F n
  have ht : TendstoInMeasure ν sq atTop id := by
    have hc := tendstoInMeasure_moving_composition hμν hνμ hμν (fun n => (pF n).measurable)
      pf.measurable (fun n => (pF n).map_eq.le) pf.map_eq.le hF (fun _ => pr.measurable) pr.measurable
      (show TendstoInMeasure ν (fun _ : ℕ => r) atTop r from by
        simp only [TendstoInMeasure,edist_self]
        intro ε hp
        simp only [hp.not_ge,ofPred_false,measure_empty]
        exact tendsto_const_nhds)
    exact TendstoInMeasure.congr (fun _ => EventuallyEq.rfl) (hνμ.ae_le ifwd) hc
  apply probability_convergence_via_finite_pieces hνμ (fun n => (pR n).measurable) pr.measurable
  intro K mK fK
  let E : Set X := f ⁻¹' K
  have mE : MeasurableSet E := pf.measurable mK
  have eMass : μ E=μ K := pf.measure_preimage mK.nullMeasurableSet
  have eFin : μ E<∞ := eMass ▸ fK
  let : IsFiniteMeasure (μ.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let B (n : ℕ) := (F n) ⁻¹' K
  have mB (n : ℕ) : MeasurableSet (B n) := (pF n).measurable mK
  have bMass (n : ℕ) : μ (B n)=μ E := ((pF n).measure_preimage mK.nullMeasurableSet).trans eMass.symm
  let c : X→ℝ := K.indicator (fun _ => 1)
  have mc : Measurable c := measurable_const.indicator mK
  have tC : TendstoInMeasure ν (fun n => c∘F n) atTop (c∘f) := by
    apply tendstoInMeasure_moving_composition hμν hνμ hμν (fun n => (pF n).measurable)
      pf.measurable (fun n => (pF n).map_eq.le) pf.map_eq.le hF (fun _ => mc) mc
    simp only [TendstoInMeasure,edist_self]
    intro ε hp
    simp only [hp.not_ge,ofPred_false,measure_empty]
    exact tendsto_const_nhds
  have tt := transfer_probability_convergence (μ:=μ.restrict E) ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hμν)
    (fun n => pr.measurable.comp (pF n).measurable) ht
  have tc := transfer_probability_convergence (μ:=μ.restrict E) ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hμν)
    (fun n => mc.comp (pF n).measurable) tC
  rw [tendstoInMeasure_iff_dist]
  intro ε ep
  have hD := (tendstoInMeasure_iff_dist.1 tt) ε ep
  have hC := (tendstoInMeasure_iff_dist.1 tc) 1 (by norm_num)
  have hTot := hD.add hC
  simp only [add_zero] at hTot
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTot (fun _ => zero_le)
  intro n
  let Z : Set X := {x | ε≤dist (R n x) (r x)}
  let S : Set X := {x | ε≤dist (sq n x) x}
  let C : Set X := {x | 1≤dist ((c∘F n) x) ((c∘f) x)}
  have mZ : MeasurableSet Z := measurableSet_le measurable_const ((pR n).measurable.dist pr.measurable)
  have mS : MeasurableSet S := measurableSet_le measurable_const
    ((pr.measurable.comp (pF n).measurable).dist measurable_id)
  have mC : MeasurableSet C := measurableSet_le measurable_const
    ((mc.comp (pF n).measurable).dist (mc.comp pf.measurable))
  have he : (F n) ⁻¹' (Z∩K) =ᵐ[μ] S∩B n := by
    filter_upwards [iF n] with x h
    apply propext
    change (ε≤dist (R n (F n x)) (r (F n x)) ∧ F n x∈K) ↔
      (ε≤dist (r (F n x)) x ∧ F n x∈K)
    change R n (F n x)=x at h
    rw [h,dist_comm x]
  change (μ.restrict K) Z≤(μ.restrict E) S+(μ.restrict E) C
  rw [Measure.restrict_apply mZ,← (pF n).measure_preimage (mZ.inter mK).nullMeasurableSet,
    measure_congr he,Measure.restrict_apply mS,Measure.restrict_apply mC]
  have hCov : S∩B n ⊆ (S∩E)∪(B n\E) := by
    intro x hx
    by_cases h : x∈E
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨hx.2,h⟩
  have hSmall : E\B n⊆C∩E := by
    intro x hx
    refine ⟨?_,hx.1⟩
    change 1≤dist (c (F n x)) (c (f x))
    have hx₁ : f x∈K := hx.1
    have hx₂ : F n x∉K := hx.2
    simp [c,hx₁,hx₂,Real.dist_eq]
  calc
    μ (S∩B n) ≤ μ (S∩E)+μ (B n\E) := (measure_mono hCov).trans (measure_union_le _ _)
    _ = μ (S∩E)+μ (E\B n) := by rw [pair_equal_mass_sdiff (B n) E (mB n) mE (bMass n) eFin.ne]
    _ ≤ μ (S∩E)+μ (C∩E) := add_le_add le_rfl (measure_mono hSmall)

end InverseStability

#print axioms tendstoInMeasure_inverses_of_forward

section ClosedBudget
variable {X Y : Type*} [MeasurableSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ ν : Measure X} {ωm : Measure Y} [Measure.OuterRegular ωm]
  {f : ℕ→X→Y} {g : X→Y}

/-- The full pushforward-budget inequality is closed in reference probability,
even for infinite physical mass. -/
theorem map_le_of_tendstoInMeasure (hμν : μ≪ν)
    (mf : ∀ n, Measurable (f n)) (mg : Measurable g)
    (hf : ∀ n, μ.map (f n)≤ωm) (t : TendstoInMeasure ν f atTop g) :
    μ.map g≤ωm := by
  classical
  obtain ⟨s,_,hs⟩ := t.exists_seq_tendsto_ae
  have hEval {O : Set Y} (oO : IsOpen O) : μ (g⁻¹' O)≤ωm O := by
    let V (i : ℕ) := ⋂ j ≥ i, (f (s j))⁻¹' O
    have mV : Monotone V := by
      intro i j h x hx
      exact mem_iInter₂.mpr (fun k hk => mem_iInter₂.mp hx k (h.trans hk))
    have hV (i : ℕ) : μ (V i)≤ωm O := by
      apply (measure_mono (iInter₂_subset i le_rfl)).trans
      rw [← Measure.map_apply (mf (s i)) oO.measurableSet]
      exact hf _ O
    have hCov : g⁻¹' O ≤ᵐ[μ] ⋃ i,V i := by
      filter_upwards [hμν.ae_le hs] with x hx h
      have H : ∀ᶠ j in atTop,f (s j) x∈O := hx.eventually (oO.mem_nhds h)
      obtain ⟨i,hi⟩ := eventually_atTop.1 H
      exact mem_iUnion.mpr ⟨i,mem_iInter₂.mpr hi⟩
    exact (measure_mono_ae hCov).trans (by rw [mV.measure_iUnion]; exact iSup_le hV)
  refine Measure.le_iff.2 (fun S mS => ?_)
  rw [Measure.map_apply mg mS]
  apply le_of_forall_gt
  intro r hr
  obtain ⟨O,hSO,oO,hO⟩ := Measure.OuterRegular.outerRegular mS r hr
  exact ((measure_mono (preimage_mono hSO)).trans (hEval oO)).trans_lt hO

end ClosedBudget

section ActionContinuity
variable {G X : Type*} [MetricSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X]
  {ν : Measure X} [IsFiniteMeasure ν] {a : ℕ→X→G} {b : X→G}

omit [SecondCountableTopology G] in
theorem tendstoInMeasure_physical_action (ma : ∀ n,Measurable (a n))
    (t : TendstoInMeasure ν a atTop b) :
    TendstoInMeasure ν (fun n x => a n x • x) atTop (fun x => b x • x) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff (fun n => ((ma n).smul measurable_id).aestronglyMeasurable)).2 ?_
  intro p hp
  obtain ⟨q,hq,he⟩ := (t.comp hp.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨q,hq,he.mono fun x hx => hx.smul tendsto_const_nhds⟩

end ActionContinuity
#print axioms map_le_of_tendstoInMeasure
#print axioms tendstoInMeasure_physical_action

end InvariantsUniversality.Transport.OrbitalComposition

public section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.LocalCrossing
open InvariantsUniversality.HKLColoring
namespace InvariantsUniversality.Transport.RadialModels

private noncomputable def truncatedDistance {G : Type*} (d : G→G→ℝ) (r : ℝ) (C : Set G) (g : G) : ℝ :=
  sInf (insert r (d g '' C))

private theorem dist_bdd_below {G : Type*} {d : G→G→ℝ} {r : ℝ} {C : Set G} {g : G}
    (hr : 0≤r) (hd : ∀ x y,0≤d x y) : BddBelow (insert r (d g '' C)) := by
  refine ⟨0,?_⟩
  rintro a (rfl|⟨z,hz,rfl⟩)
  · exact hr
  · exact hd _ _

private theorem truncatedDistance_bounds {G : Type*} {d : G→G→ℝ} {r : ℝ}
    (hr : 0≤r) (hd : ∀ x y,0≤d x y) (C : Set G) (g : G) :
    0≤truncatedDistance d r C g ∧ truncatedDistance d r C g≤r := by
  refine ⟨le_csInf (insert_nonempty _ _) ?_,csInf_le (dist_bdd_below hr hd) (mem_insert _ _)⟩
  rintro a (rfl|⟨z,hz,rfl⟩)
  · exact hr
  · exact hd _ _

private theorem truncatedDistance_lip {G : Type*} {d : G→G→ℝ} {r : ℝ}
    (hr : 0≤r) (hd : ∀ x y,0≤d x y) (hs : ∀ x y,d x y=d y x)
    (hTri : ∀ x y z,d x z≤d x y+d y z) (C : Set G) (x y : G) :
    |truncatedDistance d r C y-truncatedDistance d r C x|≤d x y := by
  have e (x y : G) : truncatedDistance d r C y-d x y≤truncatedDistance d r C x := by
    apply le_csInf (insert_nonempty _ _)
    rintro v (rfl|⟨z,hz,rfl⟩)
    · have h := (truncatedDistance_bounds hr hd C y).2
      linarith [hd x y]
    · have h : truncatedDistance d r C y≤d y z :=
        csInf_le (dist_bdd_below hr hd) (mem_insert_of_mem _ (mem_image_of_mem _ hz))
      have hτ := hTri y x z
      rw [hs y x] at hτ
      linarith
  apply abs_le.2
  constructor
  · have k := e y x
    rw [hs y x] at k
    linarith
  · linarith [e x y]

private theorem truncatedDistance_right_image {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : G→G→ℝ} {r : ℝ}
    (hRight : ∀ x y a,d (x*a) (y*a)=d x y) (C : Set G) (g h : G) :
    truncatedDistance d r ((Homeomorph.mulRight h⁻¹) '' C) g =
      truncatedDistance d r C (g*h) := by
  unfold truncatedDistance
  congr 2
  rw [image_image]
  congr 1
  funext a
  change d g (a*h⁻¹)=d (g*h) a
  simpa only [inv_mul_cancel_right] using (hRight g (a*h⁻¹) h).symm

private theorem distanceBall_isOpen {G : Type*} [TopologicalSpace G] {d : G→G→ℝ}
    (hBall : ∀ x (ε : ℝ),0<ε → {y | d x y<ε}∈𝓝 x)
    (hTri : ∀ x y z,d x z≤d x y+d y z) (g : G) (c : ℝ) :
    IsOpen {x | d g x<c} := by
  apply isOpen_iff_mem_nhds.2
  intro x hx
  have hh : 0<c-d g x := sub_pos.mpr hx
  apply mem_of_superset (hBall x _ hh)
  intro z hz
  change d x z<c-d g x at hz
  change d g z<c
  linarith [hTri g x z]

private theorem truncatedDistance_lt_iff {G : Type*} {d : G→G→ℝ} {r : ℝ}
    (hr : 0≤r) (hd : ∀ x y,0≤d x y) (C : Set G) (g : G) {c : ℝ} (hc : c≤r) :
    truncatedDistance d r C g<c ↔ ({a | d g a<c} ∩ C).Nonempty := by
  rw [truncatedDistance,csInf_lt_iff (dist_bdd_below hr hd) (insert_nonempty _ _)]
  constructor
  · rintro ⟨v,h,hv⟩
    rcases h with (rfl|⟨a,ha,rfl⟩)
    · exact (not_lt_of_ge hc hv).elim
    · exact ⟨a,hv,ha⟩
  · rintro ⟨a,ha,hCa⟩
    exact ⟨d g a,mem_insert_of_mem _ (mem_image_of_mem _ hCa),ha⟩

universe u v
section Patch
variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

omit [IsTopologicalGroup G] in
private theorem patch_has_buffer
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    {A B : Set X} (mA : MeasurableSet A) (mB : MeasurableSet B)
    {W V : Set G} (oW : IsOpen W)
    (sW : ∀ g∈W,g⁻¹∈W) (hWV : ∀ g∈W,∀ h∈W,g*h∈V)
    (hB : expansion V A⊆B) :
    ∃ D : Set X, MeasurableSet D ∧ expansion W A⊆D ∧ expansion W D⊆B := by
  let _ := upgradeStandardBorel X
  have hE {C : Set X} (mC : MeasurableSet C) : AnalyticSet (expansion W C) := by
    have e : expansion W C = (fun w : G×X => w.1 • w.2) '' (W ×ˢ C) := by
      ext y
      constructor
      · rintro ⟨g,hg,x,hx,rfl⟩
        exact ⟨(g,x),⟨hg,hx⟩,rfl⟩
      · rintro ⟨⟨g,x⟩,⟨hg,hx⟩,rfl⟩
        exact ⟨g,hg,x,hx,rfl⟩
    rw [e]
    exact (oW.measurableSet.prod mC).analyticSet_image mAct
  have hDis : Disjoint (expansion W A) (expansion W Bᶜ) := by
    apply disjoint_left.2
    rintro y ⟨g,hg,a,ha,rfl⟩ ⟨h',hh',b,hb,he⟩
    apply hb
    exact hB ⟨h'⁻¹*g,hWV _ (sW _ hh') _ hg,a,ha,by rw [mul_smul,← he,inv_smul_smul]⟩
  obtain ⟨D,hAD,hD,mD⟩ := (hE mA).measurablySeparable (hE mB.compl) hDis
  refine ⟨D,mD,hAD,?_⟩
  rintro y ⟨g,hg,x,hx,rfl⟩
  by_contra hy
  exact disjoint_left.1 hD (show x∈expansion W Bᶜ from ⟨g⁻¹,sW g hg,g • x,hy,inv_smul_smul _ _⟩) hx

set_option maxHeartbeats 3200000 in
theorem physical_patch_lipschitz_profile
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    {d : G→G→ℝ} (hd : ∀ x y,0≤d x y) (hs : ∀ x y,d x y=d y x)
    (hZero : ∀ x y,d x y=0 ↔ x=y) (hTri : ∀ x y z,d x z≤d x y+d y z)
    (hRight : ∀ x y g,d (x*g) (y*g)=d x y)
    (hBall : ∀ x ε,0<ε → {y | d x y<ε}∈𝓝 x)
    (hLoc : ∀ x (N : Set G),N∈𝓝 x → ∃ ε,0<ε ∧ {y | d x y<ε}⊆N)
    {A B : Set X} {W V : Set G} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (oW : IsOpen W) (eW : (1:G)∈W)
    (sW : ∀ g∈W,g⁻¹∈W) (hWV : ∀ g∈W,∀ h∈W,g*h∈V) (hB : expansion V A⊆B) :
    ∃ r : ℝ, 0<r ∧ r≤1 ∧ ∃ F : X→LipschitzProfile d,
      @Measurable X (LipschitzProfile d) _ (borel _) F ∧
      (∀ x h, F (h • x) = (lipschitzProfileAction hRight).smul h (F x)) ∧
      (∀ x∈A,((F x).val 1).val=r) ∧
      (∀ x∉B,((F x).val 1).val=0) := by
  classical
  obtain ⟨D,mD,hD,hDB⟩ := patch_has_buffer mAct mA mB oW sW hWV hB
  obtain ⟨a,ap,asub⟩ := hLoc 1 W (oW.mem_nhds eW)
  let r := min a 1
  have hp : 0<r := lt_min ap (by norm_num)
  have hr : r≤1 := min_le_right _ _
  have hsB : {y | d 1 y<r} ⊆ W := by
    intro y hy
    apply asub
    exact lt_of_lt_of_le (show d 1 y<r from hy) (min_le_left _ _)
  let S : Set (X×G) := {w | w.2 • w.1∉D}
  let C (x : X) := categoryCarrier (Prod.mk x ⁻¹' S)
  have mS : MeasurableSet S := (mD.preimage (mAct.comp (measurable_snd.prodMk measurable_fst))).compl
  let F (x : X) : LipschitzProfile d :=
    ⟨fun g => ⟨truncatedDistance d r (C x) g,
      (truncatedDistance_bounds hp.le hd (C x) g).1,
      (truncatedDistance_bounds hp.le hd (C x) g).2.trans hr⟩,
      fun g h => truncatedDistance_lip hp.le hd hs hTri (C x) g h⟩
  let : MeasurableSpace (LipschitzProfile d) := borel _
  let : BorelSpace (LipschitzProfile d) := ⟨rfl⟩
  obtain ⟨K,hKc,_,hK⟩ := TopologicalSpace.exists_countable_basis G
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq G
  have hBorel (g : G) : Measurable (fun x => truncatedDistance d r (C x) g) := by
    apply measurable_of_Iio
    intro c
    by_cases h : c≤r
    · have e : (fun x => truncatedDistance d r (C x) g) ⁻¹' Iio c =
          {x | ({a | d g a<c} ∩ C x).Nonempty} := by
        ext x
        exact truncatedDistance_lt_iff hp.le hd (C x) g h
      rw [e]
      exact measurable_categoryCarrier_hits hKc hK mS (distanceBall_isOpen hBall hTri g c)
    · have e : (fun x => truncatedDistance d r (C x) g) ⁻¹' Iio c = univ := by
        ext x
        exact ⟨fun _ => mem_univ _,fun _ => (truncatedDistance_bounds hp.le hd (C x) g).2.trans_lt (lt_of_not_ge h)⟩
      rw [e]
      exact MeasurableSet.univ
  have mF : Measurable F := measurable_lipschitzProfile_of_dense_eval hBall hz
    (fun n => (hBorel (z n)).subtype_mk)
  refine ⟨r,hp,hr,F,mF,?_,?_,?_⟩
  · intro x g
    have hPre : Prod.mk (g • x) ⁻¹' S =
        (Homeomorph.mulRight g⁻¹) '' (Prod.mk x ⁻¹' S) := by
      ext h
      constructor
      · intro hh
        refine ⟨h*g,?_,by simp [Homeomorph.mulRight]⟩
        change (h*g) • x∉D
        rw [mul_smul]
        exact hh
      · rintro ⟨h',hh,rfl⟩
        change (h'*g⁻¹) • (g • x)∉D
        rw [mul_smul,inv_smul_smul]
        exact hh
    have hEq : C (g • x)=(Homeomorph.mulRight g⁻¹) '' C x := by
      simp only [C,hPre,categoryCarrier_image]
    apply Subtype.ext
    funext h
    apply Subtype.ext
    change truncatedDistance d r (C (g • x)) h=truncatedDistance d r (C x) (h*g)
    rw [hEq,truncatedDistance_right_image hRight]
  · intro x hx
    exact le_antisymm (truncatedDistance_bounds hp.le hd (C x) 1).2 (le_csInf (insert_nonempty _ _) (by
      rintro _ (rfl|⟨g,hg,rfl⟩)
      · exact le_rfl
      · by_contra hh
        have hgw : g∈W := hsB (lt_of_not_ge hh)
        have e : W ∩ Prod.mk x ⁻¹' S = ∅ := eq_empty_iff_forall_notMem.2
          (fun g h => h.2 (hD ⟨g,h.1,x,hx,rfl⟩))
        apply hg W oW hgw
        rw [e]
        exact isNowhereDense_empty.isMeagre))
  · intro x hx
    have h1 : (1:G)∈C x := by
      intro O oO eO
      have e : O ∩ Prod.mk x ⁻¹' S ⊇ O∩W := by
        intro g hg
        exact ⟨hg.1,fun h => hx (hDB ⟨g⁻¹,sW g hg.2,g • x,h,inv_smul_smul _ _⟩)⟩
      exact fun h => not_isMeagre_of_isOpen (oO.inter oW) ⟨1,eO,eW⟩ (h.mono e)
    refine le_antisymm ?_ (truncatedDistance_bounds hp.le hd (C x) 1).1
    have he : d 1 1≤0 := (hZero 1 1).2 rfl |>.le
    exact (csInf_le (dist_bdd_below hp.le hd) (mem_insert_of_mem _ (mem_image_of_mem _ h1))).trans he


/-- A literal standard Borel equivariant embedding, with the exact pushed
forward physical measure regular on the entire host. -/
structure LocallyFiniteActionHost (μ : Measure X) where
  Space : Type u
  topology : TopologicalSpace Space
  locallyCompact : @LocallyCompactSpace Space topology
  polish : @PolishSpace Space topology
  action : MulAction G Space
  continuousAction : @ContinuousSMul G Space action.toSMul _ topology
  embed : X→Space
  embedding : @MeasurableEmbedding X Space _ (@borel Space topology) embed
  equivariant : ∀ g x, embed (g • x)=action.smul g (embed x)
  regular : @Measure.Regular Space (@borel Space topology) topology
    (@Measure.map X Space _ (@borel Space topology) embed μ)
  innerRegular : @Measure.InnerRegular Space (@borel Space topology) topology
    (@Measure.map X Space _ (@borel Space topology) embed μ)

set_option maxHeartbeats 5000000 in
private theorem actionHost_of_profiles
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {d : G→G→ℝ} (hBall : ∀ x ε,0<ε → {y | d x y<ε}∈𝓝 x)
    (hRight : ∀ x y g,d (x*g) (y*g)=d x y)
    (F : ℕ→X→LipschitzProfile d)
    (mF : ∀ n, @Measurable X (LipschitzProfile d) _ (borel _) (F n))
    (hF : ∀ n x g,F n (g • x)=(lipschitzProfileAction hRight).smul g (F n x))
    (hCov : ∀ x, ∃ n, ∃ g : G, 0<((F n x).val g).val)
    (hFin : ∀ n, μ {x | 0<((F n x).val 1).val}≠∞) :
    Nonempty (LocallyFiniteActionHost (G:=G) μ) := by
  classical
  obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  let K := LipschitzProfile d
  let : CompactSpace K := compact_lipschitzProfile d
  let : PolishSpace K := polish_lipschitzProfile hBall ha
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MulAction G K := lipschitzProfileAction hRight
  let : ContinuousSMul G K := continuous_lipschitzProfileAction hBall hRight
  let : TopologicalSpace M.Space := M.topology
  let : CompactSpace M.Space := M.compact
  let : PolishSpace M.Space := M.polish
  let : MeasurableSpace M.Space := borel M.Space
  let : BorelSpace M.Space := ⟨rfl⟩
  let : MulAction G M.Space := M.action
  let : ContinuousSMul G M.Space := M.continuousAction
  let Y := (ℕ→K) × M.Space
  let Yact : MulAction G Y := inferInstance
  have mY (n : ℕ) (g : G) : Continuous (fun y : Y => ((y.1 n).val g).val) :=
    continuous_subtype_val.comp ((continuous_apply g).comp
      (continuous_subtype_val.comp ((continuous_apply n).comp continuous_fst)))
  let U : Set Y := {y | ∃ n, ∃ g : G, 0<((y.1 n).val g).val}
  have oU : IsOpen U := by
    change IsOpen {y : Y | ∃ n, ∃ g : G, 0<((y.1 n).val g).val}
    have he : U = ⋃ n : ℕ, ⋃ g : G, {y : Y | 0<((y.1 n).val g).val} := by
      ext y
      simp only [U,mem_ofPred_eq,mem_iUnion]
    change IsOpen U
    rw [he]
    exact isOpen_iUnion fun n => isOpen_iUnion fun g => isOpen_lt continuous_const (mY n g)
  have hU (g : G) (y : Y) (hy : y∈U) : Yact.smul g y∈U := by
    obtain ⟨n,h,hh⟩ := hy
    refine ⟨n,h*g⁻¹,?_⟩
    change 0<((y.1 n).val ((h*g⁻¹)*g)).val
    simpa only [inv_mul_cancel_right] using hh
  let A : MulAction G U :=
    { smul := fun g y => ⟨Yact.smul g y.val,hU g y.val y.property⟩
      one_smul := fun y => Subtype.ext (Yact.one_smul y.val)
      mul_smul := fun g h y => Subtype.ext (Yact.mul_smul g h y.val) }
  have hCont : @ContinuousSMul G U A.toSMul _ _ := by
    constructor
    change Continuous (fun w : G×U => (⟨Yact.smul w.1 w.2.val,hU _ _ w.2.property⟩ : U))
    apply Continuous.subtype_mk
    exact continuous_smul.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let : PolishSpace U := oU.polishSpace
  let : LocallyCompactSpace U := oU.locallyCompactSpace
  let e (x : X) : U := ⟨(fun n => F n x,M.embed x),hCov x⟩
  have mE : Measurable e := ((Measurable.of_eval mF).prodMk M.embedding.measurable).subtype_mk
  have iE : Injective e := fun _ _ h => M.embedding.injective (congrArg (fun y : U => y.val.2) h)
  have eS (g : G) (x : X) : e (g • x)=A.smul g (e x) := by
    apply Subtype.ext
    apply Prod.ext
    · funext n
      exact hF n x g
    · exact M.equivariant g x
  have mFin : IsLocallyFiniteMeasure (μ.map e) := by
    constructor
    intro y
    obtain ⟨n,g,hp⟩ := y.property
    let O : Set U := {z | 0<((z.val.1 n).val g).val}
    have oO : IsOpen O :=
      isOpen_lt continuous_const ((mY n g).comp continuous_subtype_val)
    refine ⟨O,oO.mem_nhds hp,?_⟩
    rw [Measure.map_apply mE oO.measurableSet]
    have hEq : e ⁻¹' O = (fun x : X => g • x) ⁻¹' {x | 0<((F n x).val 1).val} := by
      ext x
      change 0<((F n x).val g).val ↔ 0<((F n (g • x)).val 1).val
      rw [hF]
      change 0<((F n x).val g).val ↔ 0<((F n x).val (1*g)).val
      rw [one_mul]
    have hc : Continuous (fun v : K => (v.val (1:G)).val) :=
      continuous_subtype_val.comp ((continuous_apply (1:G)).comp continuous_subtype_val)
    have mf : MeasurableSet {x | 0<((F n x).val 1).val} := isOpen_Ioi.measurableSet.preimage
      (hc.measurable.comp (mF n))
    rw [hEq,(hμ g).measure_preimage mf.nullMeasurableSet]
    exact (hFin n).lt_top
  let : IsLocallyFiniteMeasure (μ.map e) := mFin
  have emb : @MeasurableEmbedding X U _ (borel U) e := by
    rw [← BorelSpace.measurable_eq (α:=U)]
    exact mE.measurableEmbedding iE
  have reg : @Measure.Regular U (borel U) _ (@Measure.map X U _ (borel U) e μ) := by
    rw [← BorelSpace.measurable_eq (α:=U)]
    infer_instance
  have ireg : @Measure.InnerRegular U (borel U) _ (@Measure.map X U _ (borel U) e μ) := by
    rw [← BorelSpace.measurable_eq (α:=U)]
    infer_instance
  exact ⟨⟨U,inferInstance,inferInstance,inferInstance,A,hCont,e,emb,eS,reg,ireg⟩⟩


set_option maxHeartbeats 5400000 in
/-- The construction of a genuine locally compact Polish Radon host from
the finite-expansion condition. The null exceptional domain is not erased:
it is tagged by an extra invariant profile, so the embedding is global. -/
theorem finite_patches_has_radon_host
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hPatch : HasFiniteExpansionPatches (G:=G) μ) :
    Nonempty (LocallyFiniteActionHost (G:=G) μ) := by
  classical
  obtain ⟨A,V,hP,hNull⟩ := hPatch
  obtain ⟨d,hd,hs,hZero,hTri,hRight,hBall,hLoc⟩ := bounded_compatible_rightInvariant_distance (G:=G)
  let B (n : ℕ) := toMeasurable μ (expansion (V n) (A n))
  have bFin (n : ℕ) : μ (B n)≠∞ := by
    change μ (toMeasurable μ (expansion (V n) (A n)))≠∞
    rw [measure_toMeasurable]
    exact (hP n).2.2.2
  have hQ (n : ℕ) : ∃ r : ℝ, 0<r ∧ r≤1 ∧ ∃ F : X→LipschitzProfile d,
      @Measurable X (LipschitzProfile d) _ (borel _) F ∧
      (∀ x g, F (g • x)=(lipschitzProfileAction hRight).smul g (F x)) ∧
      (∀ x∈A n,((F x).val 1).val=r) ∧
      (∀ x∉B n,((F x).val 1).val=0) := by
    obtain ⟨W,oW,eW,hW⟩ := exists_open_nhds_one_mul_subset ((hP n).2.1.mem_nhds (hP n).2.2.1)
    refine physical_patch_lipschitz_profile mAct (fun x y => (hd x y).1) hs hZero hTri
      hRight hBall hLoc (hP n).1 (measurableSet_toMeasurable _ _) (oW.inter oW.inv)
      ⟨eW,show (1:G)⁻¹∈W from by rw [inv_one]; exact eW⟩
      (fun g hg => ⟨hg.2,show g⁻¹⁻¹∈W from by rw [inv_inv]; exact hg.1⟩)
      (fun g hg h hh => hW (Set.mul_mem_mul hg.1 hh.1)) (subset_toMeasurable _ _)
  choose R rp rle F mF hF aF bF using hQ
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  let K := LipschitzProfile d
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let P : Set X := {x | ∃ n, ∃ g : G, 0<((F n x).val g).val}
  have mP : MeasurableSet P := by
    have he : P = ⋃ n : ℕ, ⋃ j : ℕ, {x | 0<((F n x).val (a j)).val} := by
      ext x
      constructor
      · rintro ⟨n,g,hg⟩
        have o : IsOpen {b | 0<((F n x).val b).val} :=
          isOpen_lt continuous_const (continuous_lipschitzProfile_value hBall (F n x))
        obtain ⟨_,hj,⟨j,rfl⟩⟩ := ha.inter_open_nonempty _ o ⟨g,hg⟩
        exact mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨j,hj⟩⟩
      · intro h
        obtain ⟨n,hn⟩ := mem_iUnion.1 h
        obtain ⟨j,hj⟩ := mem_iUnion.1 hn
        exact ⟨n,a j,hj⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro n
    apply MeasurableSet.iUnion
    intro j
    have hc : Continuous (fun v : K => (v.val (a j)).val) :=
      continuous_subtype_val.comp ((continuous_apply (a j)).comp continuous_subtype_val)
    exact (isOpen_Ioi (a:=(0:ℝ))).measurableSet.preimage (hc.measurable.comp (mF n))
  have invP (g : G) (x : X) : g • x∈P ↔ x∈P := by
    have one (h : G) (z : X) : z∈P → h • z∈P := by
      rintro ⟨n,c,hc⟩
      refine ⟨n,c*h⁻¹,?_⟩
      rw [hF]
      change 0<((F n z).val ((c*h⁻¹)*h)).val
      rwa [inv_mul_cancel_right]
    exact ⟨fun h => by simpa only [inv_smul_smul] using one g⁻¹ (g • x) h,one g x⟩
  have nullP : μ Pᶜ=0 := by
    apply measure_mono_null _ hNull
    intro x hx h
    obtain ⟨n,hn⟩ := mem_iUnion.1 h
    exact hx ⟨n,1,(aF n x hn).symm ▸ rp n⟩
  let const (b : Set.Icc (0:ℝ) 1) : K := ⟨fun _ => b,fun g h => by
    simpa only [sub_self,abs_zero] using (hd g h).1⟩
  let J (x : X) : K := if x∈P then const ⟨0,le_rfl,zero_le_one⟩
    else const ⟨1,zero_le_one,le_rfl⟩
  have mJ : Measurable J := measurable_const.piecewise mP measurable_const
  have eJ (g : G) (x : X) : J (g • x)=(lipschitzProfileAction hRight).smul g (J x) := by
    have e (b : Set.Icc (0:ℝ) 1) : (lipschitzProfileAction hRight).smul g (const b)=const b := rfl
    simp only [J,invP]
    split <;> rw [e]
  let F' : ℕ→X→K := fun k => Nat.casesOn k J F
  apply actionHost_of_profiles mAct μ hμ hBall hRight F'
  · intro n
    cases n with
    | zero => exact mJ
    | succ n => exact mF n
  · intro n x g
    cases n with
    | zero => exact eJ g x
    | succ n => exact hF n x g
  · intro x
    by_cases hx : x∈P
    · obtain ⟨n,g,hg⟩ := hx
      exact ⟨n+1,g,hg⟩
    · refine ⟨0,1,?_⟩
      change 0<((J x).val 1).val
      simp only [J,ite_eq_right hx]
      exact zero_lt_one
  · intro n
    cases n with
    | zero =>
      have he : {x | 0<((F' 0 x).val 1).val}=Pᶜ := by
        ext x
        change 0<((J x).val 1).val ↔ x∉P
        by_cases hx : x∈P <;> simp [J,hx,const]
      rw [he,nullP]
      exact ENNReal.zero_ne_top
    | succ n =>
      apply ne_top_of_le_ne_top (bFin n)
      apply measure_mono
      intro x hx
      by_contra hb
      change 0<((F n x).val 1).val at hx
      rw [bF n x hb] at hx
      exact lt_irrefl _ hx


end Patch

/-- A continuous locally finite host supplies actual finite
expansion patches in the original space. No surjectivity, inherited
Polish topology, or conull reduction is required of the host embedding. -/
theorem continuous_locally_finite_host_has_patches {G X Y : Type*}
    [Group G] [TopologicalSpace G] [MeasurableSpace X] [MulAction G X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (μ : Measure X)
    {e : X→Y} (mE : Measurable e) (cE : ∀ (g : G) x,e (g • x)=g • e x)
    [IsLocallyFiniteMeasure (μ.map e)] :
    HasFiniteExpansionPatches (G:=G) μ := by
  classical
  by_cases hY : Nonempty Y
  · have hAux (y : Y) : ∃ U : Set G,∃ B O : Set Y,
        IsOpen U ∧ (1:G)∈U ∧ IsOpen B ∧ y∈B ∧ IsOpen O ∧
        (μ.map e) O<∞ ∧ (U ×ˢ B) ⊆ (fun p : G×Y => p.1 • p.2) ⁻¹' O := by
      obtain ⟨O,hy,oO,hO⟩ := (μ.map e).exists_isOpen_measure_lt_top y
      have hn : (fun p : G×Y => p.1 • p.2) ⁻¹' O ∈ 𝓝 (1,y) :=
        (oO.preimage continuous_smul).mem_nhds (by simpa only [mem_preimage,one_smul] using hy)
      obtain ⟨U,B,oU,hU,oB,hB,hUB⟩ := mem_nhds_prod_iff'.1 hn
      exact ⟨U,B,O,oU,hU,oB,hB,oO,hO,hUB⟩
    choose U B O oU eU oB yB oO fO hUB using hAux
    have hCover : (univ : Set Y)⊆⋃ y, B y := fun y _ => mem_iUnion.2 ⟨y,yB y⟩
    obtain ⟨a,ha⟩ := isLindelof_univ.indexed_countable_subcover B oB hCover
    refine ⟨fun n => e ⁻¹' B (a n),fun n => U (a n),fun n => ?_,?_⟩
    · refine ⟨(oB _).measurableSet.preimage mE,oU _,eU _,?_⟩
      have hs : expansion (U (a n)) (e ⁻¹' B (a n)) ⊆ e ⁻¹' O (a n) := by
        rintro t ⟨g,hg,x,hx,rfl⟩
        have hh := hUB (a n) (show (g,e x)∈U (a n) ×ˢ B (a n) from ⟨hg,hx⟩)
        change e (g • x) ∈ O (a n)
        rw [cE]
        exact hh
      apply ne_top_of_le_ne_top (fO (a n)).ne
      rw [Measure.map_apply mE (oO _).measurableSet]
      exact measure_mono hs
    · have he : (⋃ n, e ⁻¹' B (a n))ᶜ=∅ := eq_empty_iff_forall_notMem.2 (by
        intro x hx
        apply hx
        obtain ⟨n,hn⟩ := mem_iUnion.1 (ha (mem_univ (e x)))
        exact mem_iUnion.2 ⟨n,hn⟩)
      rw [he,measure_empty]
  · let : IsEmpty X := ⟨fun x => hY ⟨e x⟩⟩
    refine ⟨fun _ => ∅,fun _ => univ,
      fun _ => ⟨MeasurableSet.empty,isOpen_univ,mem_univ _,?_⟩,?_⟩
    · rw [show expansion (univ : Set G) (∅ : Set X)=∅ from Subsingleton.elim _ _,measure_empty]
      exact ENNReal.zero_ne_top
    · rw [show (⋃ _ : ℕ, (∅ : Set X))ᶜ=∅ from Subsingleton.elim _ _,measure_empty]

section Patch
variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace X] [MulAction G X]

theorem radon_host_has_finite_patches {μ : Measure X}
    (M : LocallyFiniteActionHost (G:=G) μ) : HasFiniteExpansionPatches (G:=G) μ := by
  let : TopologicalSpace M.Space := M.topology
  let : LocallyCompactSpace M.Space := M.locallyCompact
  let : PolishSpace M.Space := M.polish
  let : MeasurableSpace M.Space := borel M.Space
  let : BorelSpace M.Space := ⟨rfl⟩
  let : MulAction G M.Space := M.action
  let : ContinuousSMul G M.Space := M.continuousAction
  let : Measure.Regular (μ.map M.embed) := M.regular
  exact continuous_locally_finite_host_has_patches μ M.embedding.measurable M.equivariant

end Patch

/-- Exact Radon-host equivalence, the second item in Corollary 14.6.5.
The other two printed equivalent items are not asserted here. -/
theorem radon_host_iff_finite_patches {G : Type u} {X : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    Nonempty (LocallyFiniteActionHost (G:=G) μ) ↔ HasFiniteExpansionPatches (G:=G) μ :=
  ⟨fun ⟨M⟩ => radon_host_has_finite_patches M,finite_patches_has_radon_host mAct μ hμ⟩


section PolishGraphs
open Topology
private theorem polish_of_gdelta {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    {S : Set Z} (hS : IsGδ S) : PolishSpace S := by
  obtain ⟨U,oU,hU⟩ := hS.eq_iInter_nat
  let hP (n : ℕ) : PolishSpace (U n) := (oU n).polishSpace
  let P := Z × ((n : ℕ) → U n)
  let e (x : S) : P := (x.val,fun n => ⟨x.val,mem_iInter.1 (hU ▸ x.property) n⟩)
  have ce : Continuous e := continuous_subtype_val.prodMk
    (continuous_pi fun n => Continuous.subtype_mk continuous_subtype_val (fun x : S => mem_iInter.1 (hU ▸ x.property) n))
  have cf : Continuous (Prod.fst : P→Z) := continuous_fst
  have he : Topology.IsEmbedding e := Topology.IsEmbedding.of_comp ce cf IsEmbedding.subtypeVal
  have heq : range e = ⋂ n, {p : P | (p.2 n).val=p.1} := by
    ext p
    rw [mem_iInter]
    constructor
    · rintro ⟨x,rfl⟩ n
      exact rfl
    · intro hp
      have hp' : p.1∈S := by
        rw [hU,mem_iInter]
        intro n
        exact (hp n) ▸ (p.2 n).property
      refine ⟨⟨p.1,hp'⟩,Prod.ext rfl ?_⟩
      funext n
      exact Subtype.ext (hp n).symm
  have hClosed : IsClosed (range e) := by
    rw [heq]
    exact isClosed_iInter fun n => isClosed_eq
      (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd)) continuous_fst
  exact (show Topology.IsClosedEmbedding e from ⟨he,hClosed⟩).polishSpace

private theorem isGdelta_of_open_iff {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z]
    {A B : Set Z} (oA : IsOpen A) (oB : IsOpen B) : IsGδ {x | (x∈A ↔ x∈B)} := by
  have he : {x | (x∈A ↔ x∈B)} = (Aᶜ∪B) ∩ (Bᶜ∪A) := by
    classical
    ext x
    change (x∈A ↔ x∈B) ↔ ((x∉A ∨ x∈B) ∧ (x∉B ∨ x∈A))
    tauto
  rw [he]
  exact (oA.isClosed_compl.isGδ.union oB.isGδ).inter
    (oB.isClosed_compl.isGδ.union oA.isGδ)

end PolishGraphs

section OrbitSupport
open Topology
variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MulAction G X]
variable {d : G→G→ℝ} (hd : ∀ x y,0≤d x y ∧ d x y≤1)
  (hs : ∀ x y,d x y=d y x) (hTri : ∀ x y z,d x z≤d x y+d y z)

def orbitSec (S : Set X) (x : X) : Set G := {g | g • x∈S}

def orbitSupport (S : Set X) (x : X) : Set G := categoryCarrier (orbitSec S x)

noncomputable def orbitSupportProfile (S : Set X) (x : X) : LipschitzProfile d :=
  ⟨fun g => ⟨distanceToCategoryCarrier d (orbitSupport S x) g,
    distanceToCategoryCarrier_bound hd _ _⟩,
    abs_sub_distanceToCategoryCarrier_le (fun g h => (hd g h).1) hs hTri _⟩

omit [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] in
theorem orbitSupportProfile_equivariant
    (hRight : ∀ x y g,d (x*g) (y*g)=d x y) (S : Set X) (x : X) (g : G) :
    orbitSupportProfile hd hs hTri S (g • x)=
      (lipschitzProfileAction hRight).smul g (orbitSupportProfile hd hs hTri S x) := by
  have he : orbitSec S (g • x) = (Homeomorph.mulRight g⁻¹) '' orbitSec S x := by
    ext h
    constructor
    · intro hh
      exact ⟨h*g,by change (h*g) • x∈S; rwa [mul_smul],by
        change h*g*g⁻¹=h
        simp⟩
    · rintro ⟨h',hh,rfl⟩
      change (h'*g⁻¹) • (g • x)∈S
      rwa [mul_smul,inv_smul_smul]
  apply Subtype.ext
  funext k
  apply Subtype.ext
  change distanceToCategoryCarrier d (orbitSupport S (g • x)) k=
    distanceToCategoryCarrier d (orbitSupport S x) (k*g)
  unfold orbitSupport
  rw [he,categoryCarrier_image]
  exact distanceToCategoryCarrier_rightImage hRight _ _ _

omit [IsTopologicalGroup G] in
theorem measurable_orbitSupportProfile
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (hBall : ∀ x ε,0<ε→{y | d x y<ε}∈𝓝 x)
    {S : Set X} (mS : MeasurableSet S) :
    @Measurable X _ _ (borel _) (orbitSupportProfile hd hs hTri S) := by
  let : MeasurableSpace (LipschitzProfile d) := borel _
  let : BorelSpace (LipschitzProfile d) := ⟨rfl⟩
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  obtain ⟨B,hBc,_,hB⟩ := TopologicalSpace.exists_countable_basis G
  let W : Set (X×G) := {p | p.2 • p.1∈S}
  have mW : MeasurableSet W := mS.preimage (mAct.comp (measurable_snd.prodMk measurable_fst))
  apply measurable_lipschitzProfile_of_dense_eval hBall ha
  intro n
  exact (measurable_distanceToCategorySection hBc hB mW (fun x y => (hd x y).1) hTri hBall
    (fun x y => (hd x y).2) (a n)).subtype_mk

omit [IsTopologicalGroup G] in
private theorem orbitSupportProfile_lt_test
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (hBall : ∀ x ε,0<ε→{y | d x y<ε}∈𝓝 x)
    {S : Set X} (mS : MeasurableSet S) (x : X) (g : G) (r : ℝ) (hr : r≤1) :
    ((orbitSupportProfile hd hs hTri S x).val g).val<r ↔
      ¬ IsMeagre ({b | d g b<r} ∩ orbitSec S x) := by
  have mSec : MeasurableSet (orbitSec S x) := mS.preimage (mAct.comp
    (measurable_id.prodMk measurable_const))
  exact (distanceToCategoryCarrier_lt_iff (fun g h => (hd g h).1) _ g hr).trans
    (categoryCarrier_hits_iff mSec.baireMeasurableSet (distanceBall_isOpen hBall hTri g r))

end OrbitSupport


section GraphRefinement
open Topology TopologicalSpace
variable {G : Type u} {X : Type v} [Group G] [tG : TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MulAction G X]
variable {d : G→G→ℝ} (hBall : ∀ x ε,0<ε→{y | d x y<ε}∈𝓝 x)

include hBall in
omit [Group G] [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [MulAction G X] in
private theorem profile_compare_lt_dense {a : ℕ→G} (ha : DenseRange a)
    {f g : LipschitzProfile d} (h : ∀ n (q : ℚ), (q:ℝ)≤1 →
      ((f.val (a n)).val<(q:ℝ) ↔ (g.val (a n)).val<(q:ℝ))) : f=g := by
  have he (n : ℕ) : (f.val (a n)).val=(g.val (a n)).val := by
    apply le_antisymm
    · by_contra hbad
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_of_not_ge hbad)
      exact not_lt_of_ge hq'.le ((h n q (hq'.le.trans (f.val (a n)).property.2)).2 hq)
    · by_contra hbad
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_of_not_ge hbad)
      exact not_lt_of_ge hq'.le ((h n q (hq'.le.trans (g.val (a n)).property.2)).1 hq)
  apply (closedEmbedding_lipschitzProfile_denseEval hBall ha).injective
  funext n
  exact Subtype.ext (he n)

include hBall in
omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MulAction G X] in
private theorem profile_graph_isGdelta {t : TopologicalSpace X} [@PolishSpace X t]
    {F : X→LipschitzProfile d} (hR : ∀ (g : G) (q : ℚ), (q:ℝ)≤1 →
      IsOpen[t] {x : X | ((F x).val g).val<(q:ℝ)}) :
    IsGδ (range (fun x : X => (x,F x))) := by
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  let : PolishSpace (LipschitzProfile d) := polish_lipschitzProfile hBall ha
  let K := LipschitzProfile d
  let Q := {q : ℚ // (q:ℝ)≤1}
  have he : range (fun x : X => (x,F x)) =
      ⋂ n : ℕ, ⋂ q : Q, {z : X×K | ((z.2).val (a n)).val<(q.val:ℝ) ↔
        ((F z.1).val (a n)).val<(q.val:ℝ)} := by
    ext z
    simp only [mem_iInter]
    constructor
    · rintro ⟨x,rfl⟩ _ _
      exact Iff.rfl
    · intro hz
      refine ⟨z.1,Prod.ext rfl ?_⟩
      exact profile_compare_lt_dense hBall ha (fun n q hq => (hz n ⟨q,hq⟩).symm)
  rw [he]
  apply IsGδ.iInter
  intro n
  apply IsGδ.iInter
  intro q
  have hA : IsOpen {z : X×K | ((z.2).val (a n)).val<(q.val:ℝ)} :=
    isOpen_lt (continuous_subtype_val.comp ((continuous_apply _).comp
      (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hB : IsOpen {z : X×K | ((F z.1).val (a n)).val<(q.val:ℝ)} :=
    (hR (a n) q.val q.property).preimage continuous_fst
  exact isGdelta_of_open_iff hA hB

/-- Finer Polish topology on the same set, with exactly the old
Borel sets and the same, now still continuous, group action. -/
structure ContinuousPolishRefinement (t : TopologicalSpace X) where
  topology : TopologicalSpace X
  finer : topology≤t
  polish : @PolishSpace X topology
  borelSpace : @BorelSpace X topology _
  continuousAction : @ContinuousSMul G X _ tG topology

include hBall in
omit [MeasurableSpace G] [BorelSpace G] in
private theorem refine_by_profile [t : TopologicalSpace X] [@PolishSpace X t] [@BorelSpace X t _]
    [ca : @ContinuousSMul G X _ tG t]
    (hRight : ∀ x y g,d (x*g) (y*g)=d x y)
    {F : X→LipschitzProfile d} (mF : @Measurable X _ _ (borel _) F)
    (eqF : ∀ g x,F (g • x)=(lipschitzProfileAction hRight).smul g (F x))
    (hR : ∀ (g : G) (q : ℚ), (q:ℝ)≤1 → IsOpen[t] {x : X | ((F x).val g).val<(q:ℝ)}) :
    ∃ T : ContinuousPolishRefinement (G:=G) t, @Continuous _ _ T.topology _ F := by
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  let K := LipschitzProfile d
  let : PolishSpace K := polish_lipschitzProfile hBall ha
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MulAction G K := lipschitzProfileAction hRight
  let : ContinuousSMul G K := continuous_lipschitzProfileAction hBall hRight
  let P := X×K
  let e (x : X) : P := (x,F x)
  have mE : Measurable e := measurable_id.prodMk mF
  have iE : Injective e := fun _ _ h => congrArg Prod.fst h
  have eE : MeasurableEmbedding e := mE.measurableEmbedding iE
  have hpol : PolishSpace (range e) := polish_of_gdelta (profile_graph_isGdelta hBall hR)
  let Z := range e
  let : PolishSpace Z := hpol
  let e' : X≃Z := Equiv.ofInjective e iE
  let tP : TopologicalSpace P := inferInstance
  let t' : TopologicalSpace X := TopologicalSpace.induced e tP
  have he' : t' = TopologicalSpace.induced e' inferInstance := by
    change _=TopologicalSpace.induced e' (TopologicalSpace.induced Subtype.val tP)
    rw [induced_compose]
    rfl
  have ht' : @PolishSpace X t' := he'.symm ▸ e'.polishSpace_induced
  have hInd : @IsInducing X P t' tP e := ⟨rfl⟩
  have cE := hInd.continuous
  have cfst : @Continuous P X tP t Prod.fst := @continuous_fst _ _ t _
  have csnd : @Continuous P K tP _ Prod.snd := @continuous_snd _ _ t _
  have cId : @Continuous X X t' t id := @Continuous.comp _ _ _ t' tP t _ _ cfst cE
  have cF : @Continuous X K t' _ F := @Continuous.comp _ _ _ t' tP _ _ _ csnd cE
  have oldAct : @Continuous (G×X) X (@instTopologicalSpaceProd _ _ tG t) t (fun p => p.1 • p.2) := ca.continuous_smul
  have hAct : @ContinuousSMul G X _ tG t' := by
    let tp : TopologicalSpace (G×X) := @instTopologicalSpaceProd _ _ tG t'
    constructor
    have cNew : @Continuous (G×X) P tp tP (fun p => e (p.1 • p.2)) := by
      have cf : @Continuous (G×X) G tp tG Prod.fst := @continuous_fst _ _ tG t'
      have cs : @Continuous (G×X) X tp t' Prod.snd := @continuous_snd _ _ tG t'
      have cId' : @Continuous (G×X) X tp t Prod.snd := @Continuous.comp _ _ _ tp t' t _ _ cId cs
      have cF' : @Continuous (G×X) K tp _ (fun p => F p.2) :=
        @Continuous.comp _ _ _ tp t' _ _ _ cF cs
      let tOld : TopologicalSpace (G×X) := @instTopologicalSpaceProd _ _ tG t
      let tGK : TopologicalSpace (G×K) := inferInstance
      have cA' : @Continuous (G×X) (G×X) tp tOld id := by
        simpa only [Prod.mk.eta, ← Function.id_def] using (@Continuous.prodMk _ _ _ tG t tp _ _ cf cId')
      have cB' : @Continuous (G×X) (G×K) tp tGK (fun p => (p.1,F p.2)) :=
        @Continuous.prodMk _ _ _ tG _ tp _ _ cf cF'
      have cA : @Continuous (G×X) X tp t (fun p => p.1 • p.2) :=
        @Continuous.comp _ _ _ tp tOld t id (fun p => p.1 • p.2) oldAct cA'
      have cB : @Continuous (G×X) K tp _ (fun p => p.1 • F p.2) :=
        @Continuous.comp _ _ _ tp tGK _ _ _ continuous_smul cB'
      convert @Continuous.prodMk _ _ _ t _ tp _ _ cA cB using 1
      funext p
      exact Prod.ext rfl (eqF p.1 p.2)
    exact @IsInducing.continuous_iff _ _ _ _ _ t' tp tP hInd |>.2 cNew
  exact ⟨⟨t',continuous_id_iff_le.1 cId,ht',eE.borelSpace hInd,hAct⟩,cF⟩

end GraphRefinement


section ProfileOperations
open Topology TopologicalSpace
variable {G : Type u} {X : Type v} [Group G] [tG : TopologicalSpace G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MulAction G X]
variable {d : G→G→ℝ} (hd : ∀ x y,0≤d x y ∧ d x y≤1)
  (hs : ∀ x y,d x y=d y x) (hTri : ∀ x y z,d x z≤d x y+d y z)
  (hBall : ∀ x ε,0<ε→{y | d x y<ε}∈𝓝 x)

private theorem meagre_inter_residualEq {Z : Type*} [TopologicalSpace Z] {U S T : Set Z}
    (h : S =ᶠ[residual Z] T) : IsMeagre (U∩S) ↔ IsMeagre (U∩T) := by
  change (∀ᶠ x in residual Z, x∉U∩S) ↔ (∀ᶠ x in residual Z, x∉U∩T)
  exact ⟨fun e => (h.and e).mono fun x ⟨hx,he⟩ hT => he ⟨hT.1,(Iff.of_eq hx).2 hT.2⟩,
    fun e => (h.and e).mono fun x ⟨hx,he⟩ hS => he ⟨hS.1,(Iff.of_eq hx).1 hS.2⟩⟩

include hBall in
private theorem open_profile_open_tests [t : TopologicalSpace X] [BorelSpace X]
    [ContinuousSMul G X] {S : Set X} (oS : IsOpen S)
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (g : G) (q : ℝ) (hq : q≤1) :
    IsOpen {x | ((orbitSupportProfile hd hs hTri S x).val g).val<q} := by
  let U := {b | d g b<q}
  have oU : IsOpen U := distanceBall_isOpen hBall hTri g q
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  have he : {x | ((orbitSupportProfile hd hs hTri S x).val g).val<q}
      = ⋃ n : {n : ℕ // a n∈U}, {x | a n.val • x∈S} := by
    ext x
    rw [mem_iUnion]
    change ((orbitSupportProfile hd hs hTri S x).val g).val<q ↔ ∃ n : {n : ℕ // a n∈U}, a n.val • x∈S
    rw [orbitSupportProfile_lt_test hd hs hTri mAct hBall oS.measurableSet x g q hq]
    have oo : IsOpen (U ∩ orbitSec S x) :=
      oU.inter (oS.preimage (continuous_id.smul continuous_const))
    constructor
    · intro hn
      by_contra hb
      have hn' : (U∩orbitSec S x).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.1 h] at hn
        exact hn isNowhereDense_empty.isMeagre
      obtain ⟨_,hval,⟨n,rfl⟩⟩ := ha.inter_open_nonempty _ oo hn'
      exact hb ⟨⟨n,hval.1⟩,hval.2⟩
    · rintro ⟨n,hn⟩
      exact not_isMeagre_of_isOpen oo ⟨a n.val,n.property,hn⟩
  rw [he]
  exact isOpen_iUnion fun n => oS.preimage (continuous_const.smul continuous_id)

include hBall in
private theorem complement_profile_open_tests [t : TopologicalSpace X]
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (hDiag : ∀ x, d x x=0)
    (hLoc : ∀ x (N : Set G),N∈𝓝 x → ∃ ε,0<ε ∧ {y | d x y<ε}⊆N)
    {S : Set X} (mS : MeasurableSet S) (cS : Continuous (orbitSupportProfile hd hs hTri S))
    (g : G) (q : ℝ) (hq : q≤1) :
    IsOpen {x | ((orbitSupportProfile hd hs hTri Sᶜ x).val g).val<q} := by
  let U := {b | d g b<q}
  have oU : IsOpen U := distanceBall_isOpen hBall hTri g q
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq G
  have he : {x | ((orbitSupportProfile hd hs hTri Sᶜ x).val g).val<q}
      = ⋃ n : {n : ℕ // a n∈U}, {x | 0<((orbitSupportProfile hd hs hTri S x).val (a n.val)).val} := by
    ext x
    rw [mem_iUnion]
    change ((orbitSupportProfile hd hs hTri Sᶜ x).val g).val<q ↔ ∃ n : {n : ℕ // a n∈U}, 0<((orbitSupportProfile hd hs hTri S x).val (a n.val)).val
    rw [orbitSupportProfile_lt_test hd hs hTri mAct hBall mS.compl x g q hq]
    have mSec : BaireMeasurableSet (orbitSec S x) := (mS.preimage
      (mAct.comp (measurable_id.prodMk measurable_const))).baireMeasurableSet
    have hEq : orbitSec Sᶜ x =ᶠ[residual G] (orbitSupport S x)ᶜ :=
      (categoryCarrier_recovers_baire_set mSec).mono fun b hb => congrArg Not hb
    have oo : IsOpen (U ∩ (orbitSupport S x)ᶜ) :=
      oU.inter (isClosed_categoryCarrier _).isOpen_compl
    rw [meagre_inter_residualEq (U:=U) hEq]
    have hv (b : G) : 0<((orbitSupportProfile hd hs hTri S x).val b).val ↔ b∉orbitSupport S x := by
      have hZ := zero_distanceToCategoryCarrier_iff hd hDiag hLoc (isClosed_categoryCarrier (orbitSec S x)) b
      have h0 := ((orbitSupportProfile hd hs hTri S x).val b).property.1
      change 0<distanceToCategoryCarrier d (orbitSupport S x) b ↔ _
      change 0≤distanceToCategoryCarrier d (orbitSupport S x) b at h0
      rw [lt_iff_le_and_ne]
      exact ⟨fun h => fun h' => h.2 ((hZ.2 h').symm),
        fun h => ⟨h0,fun h' => h (hZ.1 h'.symm)⟩⟩
    constructor
    · intro hn
      have hn' : (U∩(orbitSupport S x)ᶜ).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.1 h] at hn
        exact hn isNowhereDense_empty.isMeagre
      obtain ⟨_,hval,⟨n,rfl⟩⟩ := ha.inter_open_nonempty _ oo hn'
      exact ⟨⟨n,hval.1⟩,(hv _).2 hval.2⟩
    · rintro ⟨n,hn⟩
      exact not_isMeagre_of_isOpen oo ⟨a n.val,n.property,(hv _).1 hn⟩
  rw [he]
  exact isOpen_iUnion fun n => isOpen_lt continuous_const
    (continuous_subtype_val.comp ((continuous_apply _).comp (continuous_subtype_val.comp cS)))

include hBall in
private theorem union_profile_open_tests [t : TopologicalSpace X]
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    {S : ℕ→Set X} (mS : ∀ n, MeasurableSet (S n))
    (cS : ∀ n, Continuous (orbitSupportProfile hd hs hTri (S n)))
    (g : G) (q : ℝ) (hq : q≤1) :
    IsOpen {x | ((orbitSupportProfile hd hs hTri (⋃ n, S n) x).val g).val<q} := by
  let U := {b | d g b<q}
  have he : {x | ((orbitSupportProfile hd hs hTri (⋃ n, S n) x).val g).val<q}
      = ⋃ n : ℕ, {x | ((orbitSupportProfile hd hs hTri (S n) x).val g).val<q} := by
    ext x
    rw [mem_iUnion]
    change ((orbitSupportProfile hd hs hTri (⋃ n, S n) x).val g).val<q ↔ _
    rw [orbitSupportProfile_lt_test hd hs hTri mAct hBall (MeasurableSet.iUnion mS) x g q hq]
    simp only [mem_ofPred_eq]
    simp_rw [orbitSupportProfile_lt_test hd hs hTri mAct hBall (mS _) x g q hq]
    have heq : U∩orbitSec (⋃ n,S n) x = ⋃ n, U∩orbitSec (S n) x := by
      ext b
      simp only [orbitSec,mem_inter_iff,mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨h,⟨n,hn⟩⟩ => ⟨n,h,hn⟩,fun ⟨n,h,hn⟩ => ⟨h,n,hn⟩⟩
    change ¬ IsMeagre (U∩orbitSec (⋃ n,S n) x) ↔ _
    rw [heq]
    constructor
    · intro hm
      by_contra h
      push Not at h
      exact hm (isMeagre_iUnion h)
    · rintro ⟨n,hn⟩ hm
      exact hn (hm.mono (subset_iUnion (fun k => U∩orbitSec (S k) x) n))
  rw [he]
  exact isOpen_iUnion fun n => isOpen_lt
    (continuous_subtype_val.comp ((continuous_apply g).comp (continuous_subtype_val.comp (cS n))))
    continuous_const

end ProfileOperations


section CombineRefinements
open Topology TopologicalSpace
variable {G : Type u} {X : Type v} [Group G] [tG : TopologicalSpace G] [MulAction G X]
variable [MeasurableSpace X] [t : TopologicalSpace X]
variable [pt : @PolishSpace X t] [bt : @BorelSpace X t _] [ct : @ContinuousSMul G X _ tG t]

private theorem common_polish_refinement (T : ℕ→ContinuousPolishRefinement (G:=G) t) :
    ∃ R : ContinuousPolishRefinement (G:=G) t, ∀ n, R.topology≤(T n).topology := by
  let Top : Option ℕ→TopologicalSpace X := fun n => n.elim t (fun k => (T k).topology)
  let t' : TopologicalSpace X := ⨅ n, Top n
  have ht : @PolishSpace X t' := PolishSpace.iInf ⟨none,fun n => by
    cases n with
    | none => exact le_rfl
    | some k => exact (T k).finer⟩ (fun n => by
    cases n with
    | none => exact pt
    | some k => exact (T k).polish)
  have hl (n : Option ℕ) : t'≤Top n := iInf_le _ _
  have hB : @BorelSpace X t' _ := by
    constructor
    apply Eq.symm
    apply le_antisymm
    · rw [@borel_eq_generateFrom_of_subbasis X _ t' ht.toSecondCountableTopology
        (generateFrom_iUnion_isOpen Top).symm]
      apply MeasurableSpace.generateFrom_le
      intro S hS
      obtain ⟨n,hn⟩ := mem_iUnion.1 hS
      have hB' : @BorelSpace X (Top n) _ := by
        cases n with
        | none => exact bt
        | some k => exact (T k).borelSpace
      exact by
        rw [hB'.measurable_eq]
        exact MeasurableSpace.GenerateMeasurable.basic S hn
    · rw [bt.measurable_eq]
      exact borel_anti (hl none)
  have hAct : @ContinuousSMul G X _ tG t' := by
    constructor
    apply continuous_iInf_rng.2
    intro n
    have hC : @ContinuousSMul G X _ tG (Top n) := by
      cases n with
      | none => exact ct
      | some k => exact (T k).continuousAction
    let tp : TopologicalSpace (G×X) := @instTopologicalSpaceProd _ _ tG t'
    let tpn : TopologicalSpace (G×X) := @instTopologicalSpaceProd _ _ tG (Top n)
    have hf : @Continuous (G×X) G tp tG Prod.fst := @continuous_fst _ _ tG t'
    have hs : @Continuous (G×X) X tp t' Prod.snd := @continuous_snd _ _ tG t'
    have hn : @Continuous (G×X) X tp (Top n) Prod.snd :=
      @Continuous.comp _ _ _ tp t' (Top n) _ _ (continuous_id_iff_le.2 (hl n)) hs
    have hp : @Continuous (G×X) (G×X) tp tpn id := by
      simpa only [Prod.mk.eta, ← Function.id_def] using (@Continuous.prodMk _ _ _ tG (Top n) tp _ _ hf hn)
    exact @Continuous.comp _ _ _ tp tpn (Top n) _ _ hC.continuous_smul hp
  exact ⟨⟨t',hl none,ht,hB,hAct⟩,fun n => hl (some n)⟩

end CombineRefinements

section InvariantRefinements
open Topology TopologicalSpace
variable {G : Type u} {X : Type v} [Group G] [tG : TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [MulAction G X] [t : TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [ContinuousSMul G X]

set_option maxHeartbeats 8500000 in
/-- Same underlying Borel action, with a Borel set's actual carrier
profiles continuous in a finer Polish topology. -/
theorem refine_for_orbit_support
    {d : G→G→ℝ} (hd : ∀ x y,0≤d x y ∧ d x y≤1)
    (hs : ∀ x y,d x y=d y x) (hTri : ∀ x y z,d x z≤d x y+d y z)
    (hBall : ∀ x ε,0<ε→{y | d x y<ε}∈𝓝 x)
    (hDiag : ∀ x, d x x=0)
    (hLoc : ∀ x (N : Set G),N∈𝓝 x → ∃ ε,0<ε ∧ {y | d x y<ε}⊆N)
    (hRight : ∀ x y g,d (x*g) (y*g)=d x y)
    {S : Set X} (mS : MeasurableSet S) :
    ∃ T : ContinuousPolishRefinement (G:=G) t,
      @Continuous _ _ T.topology _ (orbitSupportProfile hd hs hTri S) := by
  classical
  have mAct : Measurable (fun w : G×X => w.1 • w.2) := continuous_smul.measurable
  let F (D : Set X) := orbitSupportProfile hd hs hTri D
  let Goal (D : Set X) : Prop := ∃ T : ContinuousPolishRefinement (G:=G) t,
    @Continuous _ _ T.topology _ (F D)
  change Goal S
  induction S, mS using MeasurableSet.induction_on_open with
  | isOpen V oV =>
    exact refine_by_profile hBall hRight
      (measurable_orbitSupportProfile hd hs hTri mAct hBall oV.measurableSet)
      (fun g x => orbitSupportProfile_equivariant hd hs hTri hRight V x g)
      (fun g q hq => open_profile_open_tests hd hs hTri hBall oV mAct g q hq)
  | compl D mD hD =>
    obtain ⟨T,cT⟩ := hD
    let keep := t
    let : TopologicalSpace X := T.topology
    let : PolishSpace X := T.polish
    let : BorelSpace X := T.borelSpace
    let : ContinuousSMul G X := T.continuousAction
    obtain ⟨R,cR⟩ := refine_by_profile hBall hRight
      (measurable_orbitSupportProfile hd hs hTri mAct hBall mD.compl)
      (fun g x => orbitSupportProfile_equivariant hd hs hTri hRight Dᶜ x g)
      (fun g q hq => complement_profile_open_tests hd hs hTri hBall mAct hDiag hLoc mD cT g q hq)
    let R' : ContinuousPolishRefinement (G:=G) keep :=
      ⟨R.topology,R.finer.trans T.finer,R.polish,R.borelSpace,R.continuousAction⟩
    exact ⟨R',cR⟩
  | iUnion D _ mD hD =>
    choose T cT using hD
    obtain ⟨W,hW⟩ := common_polish_refinement T
    let keep := t
    let : TopologicalSpace X := W.topology
    let : PolishSpace X := W.polish
    let : BorelSpace X := W.borelSpace
    let : ContinuousSMul G X := W.continuousAction
    have cD (n : ℕ) : Continuous (F (D n)) := continuous_le_dom (hW n) (cT n)
    obtain ⟨R,cR⟩ := refine_by_profile hBall hRight
      (measurable_orbitSupportProfile hd hs hTri mAct hBall (MeasurableSet.iUnion mD))
      (fun g x => orbitSupportProfile_equivariant hd hs hTri hRight (⋃ n, D n) x g)
      (fun g q hq => union_profile_open_tests hd hs hTri hBall mAct mD cD g q hq)
    let R' : ContinuousPolishRefinement (G:=G) keep :=
      ⟨R.topology,R.finer.trans W.finer,R.polish,R.borelSpace,R.continuousAction⟩
    exact ⟨R',cR⟩

/-- Invariant Borel pieces become open in a finer Polish action topology
without changing the measurable structure or the action. -/
theorem invariant_borel_is_open_in_polish_refinement {S : Set X} (mS : MeasurableSet S)
    (invS : ∀ (g : G) x, g • x∈S ↔ x∈S) :
    ∃ T : ContinuousPolishRefinement (G:=G) t, IsOpen[T.topology] S := by
  obtain ⟨d,hd,hs,hZero,hTri,hRight,hBall,hLoc⟩ := bounded_compatible_rightInvariant_distance (G:=G)
  have hDiag (g : G) : d g g=0 := (hZero g g).2 rfl
  obtain ⟨T,cT⟩ := refine_for_orbit_support hd hs hTri hBall hDiag hLoc hRight mS
  let U := {g | d 1 g < (1/2 : ℝ)}
  have oU : IsOpen U := distanceBall_isOpen hBall hTri 1 _
  have hU : (1:G)∈U := by
    change d 1 1<(1/2:ℝ)
    rw [hDiag]
    norm_num
  have mAct : Measurable (fun w : G×X => w.1 • w.2) := continuous_smul.measurable
  have hS : S = {x | ((orbitSupportProfile hd hs hTri S x).val 1).val<(1/2:ℝ)} := by
    ext x
    change x∈S ↔ ((orbitSupportProfile hd hs hTri S x).val 1).val<(1/2:ℝ)
    rw [orbitSupportProfile_lt_test hd hs hTri mAct hBall mS x 1 _ (by norm_num)]
    change x∈S ↔ ¬ IsMeagre (U∩orbitSec S x)
    by_cases hx : x∈S
    · have he : orbitSec S x=univ := eq_univ_of_forall fun g => (invS g x).2 hx
      rw [he,inter_univ]
      exact ⟨fun _ => not_isMeagre_of_isOpen oU ⟨1,hU⟩,fun _ => hx⟩
    · have he : orbitSec S x=∅ := eq_empty_iff_forall_notMem.2 fun g h => hx ((invS g x).1 h)
      rw [he,inter_empty]
      exact ⟨fun h => (hx h).elim,fun h => (h isNowhereDense_empty.isMeagre).elim⟩
  refine ⟨T,?_⟩
  rw [hS]
  let : TopologicalSpace X := T.topology
  exact isOpen_lt (continuous_subtype_val.comp ((continuous_apply (1:G)).comp
    (continuous_subtype_val.comp cT))) continuous_const

end InvariantRefinements


section CompatibleModels
open Topology TopologicalSpace
variable {G : Type u} {X : Type v} [Group G] [tG : TopologicalSpace G] [MulAction G X]
variable [MeasurableSpace X]

/-- Exact same underlying Borel space and group operation; the
chosen topology is on the original point type. -/
structure LocallyFiniteCompatibleActionTopology (μ : Measure X) where
  topology : TopologicalSpace X
  polish : @PolishSpace X topology
  borelSpace : @BorelSpace X topology _
  continuousAction : @ContinuousSMul G X _ tG topology
  finite : @IsLocallyFiniteMeasure X _ topology μ

private theorem isOpen_pullback_range_model [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure X} (M : LocallyFiniteActionHost (G:=G) μ) :
    Nonempty (LocallyFiniteCompatibleActionTopology (G:=G) μ) := by
  let old : TopologicalSpace M.Space := M.topology
  let : PolishSpace M.Space := M.polish
  let : LocallyCompactSpace M.Space := M.locallyCompact
  let : MeasurableSpace M.Space := borel M.Space
  let : BorelSpace M.Space := ⟨rfl⟩
  let : MulAction G M.Space := M.action
  let : ContinuousSMul G M.Space := M.continuousAction
  let : Measure.Regular (μ.map M.embed) := M.regular
  let : IsLocallyFiniteMeasure (μ.map M.embed) := inferInstance
  let S := range M.embed
  have mS : MeasurableSet S := M.embedding.measurableSet_range
  have invS (g : G) (y : M.Space) : g • y∈S ↔ y∈S := by
    have h (k : G) (z : M.Space) : z∈S → k • z∈S := by
      rintro ⟨x,rfl⟩
      exact ⟨k • x,M.equivariant k x⟩
    exact ⟨fun hh => by simpa only [inv_smul_smul] using h g⁻¹ (g • y) hh,h g y⟩
  obtain ⟨T,oS⟩ := invariant_borel_is_open_in_polish_refinement mS invS
  have finite_open (x : X) : ∃ O : Set M.Space, M.embed x∈O ∧ IsOpen[old] O ∧ (μ.map M.embed) O<∞ :=
    (μ.map M.embed).exists_isOpen_measure_lt_top (M.embed x)
  let : TopologicalSpace M.Space := T.topology
  let : PolishSpace M.Space := T.polish
  let : BorelSpace M.Space := T.borelSpace
  let : ContinuousSMul G M.Space := T.continuousAction
  let : PolishSpace S := oS.polishSpace
  let e' : X ≃ S := Equiv.ofInjective M.embed M.embedding.injective
  let t' : TopologicalSpace X := TopologicalSpace.induced M.embed T.topology
  have hPol : @PolishSpace X t' := by
    have he : t'=TopologicalSpace.induced e' inferInstance := by
      change _=TopologicalSpace.induced e' (TopologicalSpace.induced Subtype.val T.topology)
      rw [induced_compose]
      rfl
    exact he.symm ▸ e'.polishSpace_induced
  have hInd : @IsInducing X M.Space t' T.topology M.embed := ⟨rfl⟩
  have hB : @BorelSpace X t' _ := M.embedding.borelSpace hInd
  let : TopologicalSpace X := t'
  let : PolishSpace X := hPol
  let : BorelSpace X := hB
  have hC : ContinuousSMul G X := by
    constructor
    apply hInd.continuous_iff.2
    have cF : Continuous (fun w : G×X => w.1 • M.embed w.2) :=
      continuous_smul.comp (continuous_fst.prodMk (hInd.continuous.comp continuous_snd))
    convert cF using 1
    funext w
    exact M.equivariant w.1 w.2
  have hFin : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨O,hO,oO,fO⟩ := finite_open x
    have oo : IsOpen O := T.finer O oO
    have op : IsOpen (M.embed ⁻¹' O) := oo.preimage hInd.continuous
    exact ⟨M.embed ⁻¹' O,op.mem_nhds hO,
      (Measure.map_apply M.embedding.measurable oo.measurableSet).symm ▸ fO⟩
  exact ⟨⟨t',hPol,hB,hC,hFin⟩⟩

theorem compatible_locally_finite_has_patches {μ : Measure X}
    (T : LocallyFiniteCompatibleActionTopology (G:=G) μ) : HasFiniteExpansionPatches (G:=G) μ := by
  let : TopologicalSpace X := T.topology
  let : PolishSpace X := T.polish
  let : BorelSpace X := T.borelSpace
  let : ContinuousSMul G X := T.continuousAction
  let : IsLocallyFiniteMeasure μ := T.finite
  have : IsLocallyFiniteMeasure (μ.map id) := by rwa [Measure.map_id]
  exact continuous_locally_finite_host_has_patches μ measurable_id (fun _ _ => rfl)

theorem compatible_locally_finite_iff_patches [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace X]
    (mAct : Measurable (fun w : G×X => w.1 • w.2))
    (μ : Measure X) (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    Nonempty (LocallyFiniteCompatibleActionTopology (G:=G) μ) ↔ HasFiniteExpansionPatches (G:=G) μ :=
  ⟨fun ⟨T⟩ => compatible_locally_finite_has_patches T,fun h => by
    obtain ⟨M⟩ := finite_patches_has_radon_host mAct μ hμ h
    exact isOpen_pullback_range_model M⟩

end CompatibleModels


section PrintedSpatialClauses
variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
  [MulAction G X]

/-- The first two items of Corollary 14.6.5, with no loss of the original
space, action, or measure. The orbital-group item is independent of
this formulation. -/
theorem printed_locally_finite_models_spatial_clauses
    (mAct : Measurable (fun w : G×X => w.1 • w.2)) (μ : Measure X) [SigmaFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    (HasVanishingInvolutionCrossing (G:=G) μ ↔ Nonempty (LocallyFiniteCompatibleActionTopology (G:=G) μ)) ∧
    (HasVanishingLocalCrossing (G:=G) μ ↔ Nonempty (LocallyFiniteActionHost (G:=G) μ)) ∧
    (HasFiniteExpansionPatches (G:=G) μ ↔ Nonempty (LocallyFiniteCompatibleActionTopology (G:=G) μ)) ∧
    (HasFiniteExpansionPatches (G:=G) μ ↔ Nonempty (LocallyFiniteActionHost (G:=G) μ)) := by
  have h := printed_crossing_mass_finite_neighborhoods mAct μ hμ
  have h1 := (compatible_locally_finite_iff_patches mAct μ hμ).symm
  have h2 := (radon_host_iff_finite_patches mAct μ hμ).symm
  exact ⟨h.1.trans (h.2.1.trans h1),h.2.1.trans h2,h1,h2⟩

end PrintedSpatialClauses

#print axioms printed_locally_finite_models_spatial_clauses

#print axioms compatible_locally_finite_iff_patches
#print axioms invariant_borel_is_open_in_polish_refinement
#print axioms polish_of_gdelta
#print axioms measurable_orbitSupportProfile

section OpenImages
open Topology TopologicalSpace Metric
namespace OpenImage

private theorem complete_source_open_image_gdelta {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MetricSpace Y] {f : X→Y} (cf : Continuous f) (of : IsOpenMap f) (sf : Surjective f) :
    IsGδ (range (fun y : Y => (y : UniformSpace.Completion Y))) := by
  classical
  let C := UniformSpace.Completion Y
  let i (y : Y) : C := y
  have hi : IsEmbedding i := UniformSpace.Completion.coe_isometry.isEmbedding
  have di : DenseRange i := UniformSpace.Completion.denseRange_coe
  let lift (S : Set Y) : Set C := (closure (i '' Sᶜ))ᶜ
  have oLift (S : Set Y) : IsOpen (lift S) := isClosed_closure.isOpen_compl
  have eLift (S : Set Y) (oS : IsOpen S) : i ⁻¹' lift S=S := by
    unfold lift
    rw [preimage_compl,← hi.closure_eq_preimage_closure_image,oS.isClosed_compl.closure_eq,compl_compl]
  obtain ⟨B,cB,_,hB⟩ := TopologicalSpace.exists_countable_basis X
  let : Countable B := cB.to_subtype
  let J := Option B
  let U (j : J) : Set X := j.elim univ Subtype.val
  have oU (j : J) : IsOpen (U j) := by
    cases j with
    | none => exact isOpen_univ
    | some j => exact hB.isOpen j.property
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0<r n := by dsimp [r]; positivity
  have rlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let valid (n : ℕ) (j k : J) := U k⊆U j ∧ ∀ a∈U k, ∀ b∈U k, dist a b≤r n
  have child_exists (n : ℕ) (j : J) (x : X) (hx : x∈U j) :
      ∃ k : J, x∈U k ∧ valid n j k := by
    have hn : U j∩ball x (r n/2)∈𝓝 x := (oU j).inter isOpen_ball |>.mem_nhds
      ⟨hx,mem_ball_self (div_pos (hr n) (by norm_num))⟩
    obtain ⟨V,hV,hxV,hVU⟩ := hB.mem_nhds_iff.1 hn
    refine ⟨some ⟨V,hV⟩,hxV,subset_trans hVU inter_subset_left,fun a ha b hb => ?_⟩
    have ha' := mem_ball.1 (hVU ha).2
    have hb' := mem_ball.1 (hVU hb).2
    linarith [dist_triangle a x b,dist_comm x b]
  let A (j : J) := lift (f '' U j)
  let P (n : ℕ) (j : J) := ⋃ k : {k : J // valid n j k}, A k.val
  have oP (n : ℕ) (j : J) : IsOpen (P n j) := isOpen_iUnion fun k => oLift _
  let W := A none ∩ ⋂ n : ℕ, ⋂ j : J, ((A j)ᶜ∪P n j)
  have gW : IsGδ W := (oLift _).isGδ.inter (IsGδ.iInter fun n => IsGδ.iInter fun j =>
    (oLift _).isClosed_compl.isGδ.union (oP n j).isGδ)
  have hExact (j : J) (y : Y) : i y∈A j ↔ y∈f '' U j := by
    change y∈i ⁻¹' lift (f '' U j) ↔ _
    rw [eLift _ (of _ (oU j))]
  have hW : range i=W := by
    apply Subset.antisymm
    · rintro z ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := sf y
      refine ⟨(hExact none _).2 ⟨x,mem_univ _,rfl⟩,?_⟩
      apply mem_iInter.2
      intro n
      apply mem_iInter.2
      intro j
      by_cases hj : i (f x)∈A j
      · obtain ⟨a,ha,he⟩ := (hExact j _).1 hj
        obtain ⟨k,hak,hk⟩ := child_exists n j a ha
        exact Or.inr (mem_iUnion.2 ⟨⟨k,hk⟩,(hExact k _).2 ⟨a,hak,he⟩⟩)
      · exact Or.inl hj
    · intro z hz
      have step (n : ℕ) (j : J) (hj : z∈A j) : ∃ k : J, z∈A k ∧ valid n j k := by
        have hh := mem_iInter.1 (mem_iInter.1 hz.2 n) j
        obtain ⟨k,hk⟩ := mem_iUnion.1 (hh.resolve_left (fun h => h hj))
        exact ⟨k.val,hk,k.property⟩
      let seq : ℕ→{j : J // z∈A j} := Nat.rec ⟨none,hz.1⟩
        (fun n j => ⟨(step n j.val j.property).choose,(step n j.val j.property).choose_spec.1⟩)
      have hSeq (n : ℕ) : valid n (seq n).val (seq (n+1)).val :=
        (step n (seq n).val (seq n).property).choose_spec.2
      have hOne (n : ℕ) : ∃ x∈U (seq (n+1)).val, dist (i (f x)) z<r n := by
        have op : IsOpen (ball z (r n)∩A (seq (n+1)).val) :=
          isOpen_ball.inter (oLift _)
        obtain ⟨_,hh,⟨y,rfl⟩⟩ := di.inter_open_nonempty _ op
          ⟨z,mem_ball_self (hr n),(seq (n+1)).property⟩
        obtain ⟨x,hx,hfx⟩ := (hExact _ _).1 hh.2
        refine ⟨x,hx,?_⟩
        rw [hfx]
        exact hh.1
      choose x hx hNear using hOne
      have anti : Antitone (fun n => U (seq n).val) :=
        antitone_nat_of_succ_le fun n => (hSeq n).1
      have hCauchy : CauchySeq x := by
        apply Metric.cauchySeq_iff.2
        intro ε hε
        obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 rlim ε hε
        refine ⟨N,fun i hi j hj => ?_⟩
        have hi' := anti (Nat.succ_le_succ hi) (hx i)
        have hj' := anti (Nat.succ_le_succ hj) (hx j)
        have hBnd := (hSeq N).2 _ hi' _ hj'
        have hlt := hN N le_rfl
        rw [Real.dist_eq,sub_zero,abs_of_pos (hr N)] at hlt
        exact hBnd.trans_lt hlt
      obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hCauchy
      have hAbove : Tendsto (fun n => i (f (x n))) atTop (𝓝 z) := by
        apply Metric.tendsto_atTop.2
        intro ε hp
        obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 rlim ε hp
        refine ⟨N,fun n hn => (hNear n).trans ?_⟩
        have he := hN n hn
        rwa [Real.dist_eq,sub_zero,abs_of_pos (hr n)] at he
      exact ⟨f w,tendsto_nhds_unique (hi.continuous.continuousAt.tendsto.comp
        (cf.continuousAt.tendsto.comp hw)) hAbove⟩
  exact hW.symm ▸ gW

/-- An open continuous surjection from a Polish space onto a metrizable
space provides a complete metrizable topology on its actual target. -/
theorem polish_of_open_surjection {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    {f : X→Y} (cf : Continuous f) (of : IsOpenMap f) (sf : Surjective f) : PolishSpace Y := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  let := upgradeIsCompletelyMetrizable X
  let e (y : Y) : UniformSpace.Completion Y := y
  let Z := range e
  let : PolishSpace Z := polish_of_gdelta (complete_source_open_image_gdelta cf of sf)
  let E : Y≃Z := Equiv.ofInjective e UniformSpace.Completion.coe_isometry.injective
  have he : Topology.IsEmbedding E := Topology.IsEmbedding.of_comp (by
    exact UniformSpace.Completion.coe_isometry.continuous.subtype_mk _)
    continuous_subtype_val UniformSpace.Completion.coe_isometry.isEmbedding
  exact (show Topology.IsClosedEmbedding E from ⟨he,by rw [E.surjective.range_eq]; exact isClosed_univ⟩).polishSpace


/-- The quotient topology, not a replacement Borel realization. -/
theorem polish_normal_quotient {G : Type*} [Group G] [TopologicalSpace G] [PolishSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (hN : IsClosed (N:Set G)) :
    PolishSpace (G ⧸ N) := by
  let : IsClosed (N:Set G) := hN
  exact polish_of_open_surjection QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe
    QuotientGroup.mk_surjective


/-- Criterion for openness of the *actual* displacement quotient,
on any fibre-saturated domain with its inherited topology. -/
theorem open_kernel_quotient_from_fibre_shifts {D Y : Type*}
    [TopologicalSpace D] (f : D→Y)
    (shifts : ∀ x y, f x=f y → ∃ φ : D≃ₜD, φ x=y ∧ ∀ z, f (φ z)=f z) :
    IsOpenQuotientMap (@Quotient.mk' _ (Setoid.ker f)) := by
  classical
  let q := @Quotient.mk' _ (Setoid.ker f)
  apply IsOpenQuotientMap.of_isOpenMap_isQuotientMap _ isQuotientMap_quotient_mk'
  intro U oU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.1
  apply isOpen_iff_mem_nhds.2
  intro y hy
  obtain ⟨x,hx,he⟩ := hy
  have he' : f x=f y := Quotient.exact he
  obtain ⟨φ,hφ,hF⟩ := shifts x y he'
  have om : IsOpen (φ '' U) := φ.isOpenMap _ oU
  have hym : y∈φ '' U := ⟨x,hx,hφ⟩
  apply mem_of_superset (om.mem_nhds hym)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,hz,Quotient.sound ((hF z).symm)⟩

/-- A group evaluation map with right fibres given by a single physical
right multiplier has an open quotient on every saturated domain. -/
theorem open_saturated_action_quotient {K Y : Type*}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (f : K→Y) (A : Set Y)
    (hr : ∀ x y, f x=f y → ∀ z, f (z*(x⁻¹*y))=f z) :
    IsOpenQuotientMap (@Quotient.mk' _ (Setoid.ker (fun x : f ⁻¹' A => f x.val))) := by
  apply open_kernel_quotient_from_fibre_shifts
  intro x y hxy
  let c := x.val⁻¹*y.val
  let R : K≃ₜK := Homeomorph.mulRight c
  have ha (z : K) : f (R z)=f z := hr x.val y.val hxy z
  have hb (z : K) : f (R.symm z)=f z := by rw [← ha (R.symm z),R.apply_symm_apply]
  let φ : (f ⁻¹' A)≃ₜ(f ⁻¹' A) :=
    { toFun := fun z => ⟨R z.val,by change f (R z.val)∈A; rw [ha]; exact z.property⟩
      invFun := fun z => ⟨R.symm z.val,by change f (R.symm z.val)∈A; rw [hb]; exact z.property⟩
      left_inv := fun z => Subtype.ext (R.symm_apply_apply z.val)
      right_inv := fun z => Subtype.ext (R.apply_symm_apply z.val)
      continuous_toFun := (R.continuous.comp continuous_subtype_val).subtype_mk (fun z => by
        change f (R z.val)∈A
        rw [ha]
        exact z.property)
      continuous_invFun := (R.symm.continuous.comp continuous_subtype_val).subtype_mk (fun z => by
        change f (R.symm z.val)∈A
        rw [hb]
        exact z.property) }
  refine ⟨φ,Subtype.ext ?_,fun z => ha z.val⟩
  change x.val*(x.val⁻¹*y.val)=y.val
  exact mul_inv_cancel_left _ _

end OpenImage
end OpenImages
#print axioms OpenImage.polish_of_open_surjection
#print axioms OpenImage.polish_normal_quotient
#print axioms OpenImage.open_saturated_action_quotient
end InvariantsUniversality.Transport.RadialModels


public section
open MeasureTheory Function Filter Set Topology
open scoped MeasureTheory Topology ENNReal
namespace InvariantsUniversality.Transport.OrbitalAlgebra
open InvariantsUniversality.Transport.DisplacementTopology
open InvariantsUniversality.Transport.OrbitalComposition
noncomputable section
section LocalFinite
variable {G X : Type*} [Group G] [MetricSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {μ ν : Measure X} [SigmaFinite μ] [IsLocallyFiniteMeasure μ] [IsFiniteMeasure ν]
  (hμν : μ≪ν) (hνμ : ν≪μ)
  (mAct : Measurable (fun p : G×X=>p.1 • p.2))
  (T : PhysicalLZeroTopology (Y:=G) ν) (U : PhysicalLZeroTopology (Y:=X) ν)

local notation "MM" => (X→ₘ[ν]G)
local notation "NN" => (X→ₘ[ν]X)
local notation "DD" => PhysicalDisplacements hμν hνμ mAct
local notation "QQ" => PhysicalOrbitFullGroup hμν hνμ mAct
local notation "qP" => physicalDisplacementProjection hμν hνμ mAct

omit [SecondCountableTopology G] [IsTopologicalGroup G] [CompleteSpace X] in
private theorem aeActionImage_continuous :
    @Continuous _ _ T.topology U.topology (aeActionImage mAct : MM→NN) := by
  let : TopologicalSpace MM := T.topology
  let : TopologicalSpace NN := U.topology
  let : PolishSpace MM := T.polish
  apply continuous_iff_seqContinuous.2
  intro a b ha
  apply (U.exactSequence _ _).2
  have hc := tendstoInMeasure_physical_action (fun n => (a n).measurable) ((T.exactSequence _ _).1 ha)
  exact TendstoInMeasure.congr (fun n => (aeActionImage_eq mAct (a n)).symm)
    (aeActionImage_eq mAct b).symm hc

/-- Graph of a displacement together with the actual inverse of its
forward move. Neither compactness nor freeness is required. -/
private def PhysicalUndoGraph : Set (MM×NN) :=
  {p | Measure.map (aeActionImage mAct p.1) μ≤μ ∧ Measure.map p.2 μ≤μ ∧
    (p.2∘aeActionImage mAct p.1 : X→X)=ᵐ[ν]id ∧
    (aeActionImage mAct p.1∘p.2 : X→X)=ᵐ[ν]id}

include hμν hνμ in
omit [SecondCountableTopology G] [IsTopologicalGroup G] in
set_option maxHeartbeats 1800000 in
private theorem physicalUndoGraph_isClosed :
    @IsClosed _ (@instTopologicalSpaceProd _ _ T.topology U.topology)
      (PhysicalUndoGraph (μ:=μ) mAct) := by
  let : TopologicalSpace MM := T.topology
  let : TopologicalSpace NN := U.topology
  let : PolishSpace MM := T.polish
  let : PolishSpace NN := U.polish
  apply isSeqClosed_iff_isClosed.1
  intro p q hp hq
  let f (n : ℕ) : NN := aeActionImage mAct (p n).1
  let r (n : ℕ) : NN := (p n).2
  let F := aeActionImage mAct q.1
  let R := q.2
  have hp' (n : ℕ) : Measure.map (f n) μ≤μ ∧ Measure.map (r n) μ≤μ ∧
      (r n∘f n : X→X)=ᵐ[ν]id ∧ (f n∘r n : X→X)=ᵐ[ν]id := hp n
  have hF : TendstoInMeasure ν (fun n => (f n : X→X)) atTop F :=
    (U.exactSequence _ _).1 (((aeActionImage_continuous mAct T U).comp continuous_fst).continuousAt.tendsto.comp hq)
  have hR : TendstoInMeasure ν (fun n => (r n : X→X)) atTop R :=
    (U.exactSequence _ _).1 (continuous_snd.continuousAt.tendsto.comp hq)
  have lF := map_le_of_tendstoInMeasure hμν (fun n => (f n).measurable) F.measurable (fun n => (hp' n).1) hF
  have lR := map_le_of_tendstoInMeasure hμν (fun n => (r n).measurable) R.measurable (fun n => (hp' n).2.1) hR
  refine ⟨lF,lR,?_,?_⟩
  · have hc := tendstoInMeasure_moving_composition hμν hνμ hμν (fun n => (f n).measurable)
      F.measurable (fun n => (hp' n).1) lF hF (fun n => (r n).measurable) R.measurable hR
    have h0 : TendstoInMeasure ν (fun _ : ℕ => (id:X→X)) atTop id := by
      simp only [TendstoInMeasure,edist_self]
      intro ε hp
      simp only [hp.not_ge,ofPred_false,measure_empty]
      exact tendsto_const_nhds
    exact tendstoInMeasure_ae_unique hc
      (TendstoInMeasure.congr (fun n => (hp' n).2.2.1.symm) EventuallyEq.rfl h0)
  · have hc := tendstoInMeasure_moving_composition hμν hνμ hμν (fun n => (r n).measurable)
      R.measurable (fun n => (hp' n).2.1) lR hR (fun n => (f n).measurable) F.measurable hF
    have h0 : TendstoInMeasure ν (fun _ : ℕ => (id:X→X)) atTop id := by
      simp only [TendstoInMeasure,edist_self]
      intro ε hp
      simp only [hp.not_ge,ofPred_false,measure_empty]
      exact tendsto_const_nhds
    exact tendstoInMeasure_ae_unique hc
      (TendstoInMeasure.congr (fun n => (hp' n).2.2.2.symm) EventuallyEq.rfl h0)

include hμν in
omit [SecondCountableTopology G] [IsTopologicalGroup G] [CompleteSpace X] [ContinuousSMul G X]
  [SigmaFinite μ] [IsLocallyFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem physicalUndoGraph_makeAuto (p : ↥(PhysicalUndoGraph (μ:=μ) mAct)) :
    ∃ a : PhysicalAEAuto μ ν, a.forward=aeActionImage mAct p.val.1 ∧ a.inverse=p.val.2 := by
  let a := aeActionImage mAct p.val.1
  let b := p.val.2
  have h : μ.map a≤μ ∧ μ.map b≤μ ∧ (b∘a:X→X)=ᵐ[ν]id ∧ (a∘b:X→X)=ᵐ[ν]id := p.property
  have eA : μ.map a=μ := by
    apply le_antisymm h.1
    calc
      μ = (μ.map b).map a := by
        rw [Measure.map_map a.measurable b.measurable, Measure.map_congr (hμν.ae_le h.2.2.2),Measure.map_id]
      _ ≤ μ.map a := Measure.map_mono h.2.1 a.measurable
  have eB : μ.map b=μ := by
    apply le_antisymm h.2.1
    calc
      μ = (μ.map a).map b := by
        rw [Measure.map_map b.measurable a.measurable, Measure.map_congr (hμν.ae_le h.2.2.1),Measure.map_id]
      _ ≤ μ.map b := Measure.map_mono h.1 b.measurable
  exact ⟨⟨a,b,eA,eB,h.2.2.1,h.2.2.2⟩,rfl,rfl⟩

include hμν hνμ in
omit [SecondCountableTopology G] in
private theorem inverseCoordinate_continuous :
    let _: TopologicalSpace MM := T.topology
    let _: TopologicalSpace NN := U.topology
    Continuous (fun d : DD => (qP d).val.inverse) := by
  let : TopologicalSpace MM := T.topology
  let : TopologicalSpace NN := U.topology
  let : PolishSpace MM := T.polish
  apply continuous_iff_seqContinuous.2
  intro a b ha
  let A (n : ℕ) := (qP (a n)).val
  let B := (qP b).val
  have eA (n : ℕ) : aeActionImage mAct (a n).val=(A n).forward :=
    physicalDisplacementProjection_forward hμν hνμ mAct (a n)
  have eB : aeActionImage mAct b.val=B.forward :=
    physicalDisplacementProjection_forward hμν hνμ mAct b
  have t : Tendsto (fun n => (A n).forward) atTop (𝓝 B.forward) := by
    have he := (((aeActionImage_continuous mAct T U).comp continuous_subtype_val).continuousAt.tendsto.comp ha)
    change Tendsto (fun n => aeActionImage mAct (a n).val) atTop (𝓝 (aeActionImage mAct b.val)) at he
    rw [eB] at he
    exact he.congr (fun n => eA n)
  have fprep (n : ℕ) : MeasurePreserving ((A n).forward : X→X) μ μ :=
    ⟨(A n).forward.measurable,(A n).map_forward⟩
  have rprep (n : ℕ) : MeasurePreserving ((A n).inverse : X→X) μ μ :=
    ⟨(A n).inverse.measurable,(A n).map_inverse⟩
  apply (U.exactSequence _ _).2
  exact tendstoInMeasure_inverses_of_forward hμν hνμ fprep rprep
    ⟨B.forward.measurable,B.map_forward⟩ ⟨B.inverse.measurable,B.map_inverse⟩
    (fun n => hμν.ae_le (A n).inv_fwd) (hμν.ae_le B.inv_fwd) ((U.exactSequence _ _).1 t)

include hμν hνμ U in
omit [SecondCountableTopology G] in
set_option maxHeartbeats 1800000 in
private theorem physicalDisplacement_polish_under_localFinite :
    let _ : TopologicalSpace MM := T.topology
    PolishSpace DD := by
  let : TopologicalSpace MM := T.topology
  let : TopologicalSpace NN := U.topology
  let : PolishSpace MM := T.polish
  let : PolishSpace NN := U.polish
  let H := ↥(PhysicalUndoGraph (μ:=μ) (ν:=ν) mAct)
  let : PolishSpace H := (physicalUndoGraph_isClosed hμν hνμ mAct T U).polishSpace
  let F (d : DD) : H := ⟨(d.val,(qP d).val.inverse),by
    have h := physicalDisplacementProjection_forward hμν hνμ mAct d
    change Measure.map (aeActionImage mAct d.val) μ≤μ ∧
      μ.map (qP d).val.inverse≤μ ∧
      ((qP d).val.inverse∘aeActionImage mAct d.val : X→X)=ᵐ[ν]id ∧
      (aeActionImage mAct d.val∘(qP d).val.inverse : X→X)=ᵐ[ν]id
    rw [h]
    exact ⟨(qP d).val.map_forward.le,(qP d).val.map_inverse.le,(qP d).val.inv_fwd,(qP d).val.fwd_inv⟩⟩
  have Fsurj : Surjective F := by
    intro h
    obtain ⟨a,ea,ha⟩ := physicalUndoGraph_makeAuto hμν mAct h
    let q : QQ := ⟨a,h.val.1,ea.symm⟩
    let d : DD := ⟨h.val.1,q,ea.symm⟩
    have eq : qP d=q := by
      apply Subtype.ext
      exact PhysicalAEAuto.ext_forward hμν hνμ _ _
        ((physicalDisplacementProjection_forward hμν hνμ mAct d).symm.trans ea.symm)
    refine ⟨d,Subtype.ext (Prod.ext rfl ?_)⟩
    change (qP d).val.inverse=h.val.2
    exact eq.symm ▸ ha
  have cF : Continuous F := (continuous_subtype_val.prodMk
    (inverseCoordinate_continuous hμν hνμ mAct T U)).subtype_mk _
  have cP : Continuous (fun h : H => h.val.1) := continuous_fst.comp continuous_subtype_val
  have hE : IsEmbedding F := by
    apply IsEmbedding.of_comp cF cP
    exact IsEmbedding.subtypeVal
  exact (show IsClosedEmbedding F from ⟨hE,Fsurj.range_eq.symm ▸ isClosed_univ⟩).polishSpace

include hμν hνμ in
omit [Group G] [IsTopologicalGroup G] [MulAction G X] [ContinuousSMul G X] in
private theorem continuous_move_composition {A : Type*} [TopologicalSpace A] [SequentialSpace A]
    {a : A→MM} {p : A→NN} (ca : @Continuous _ _ _ T.topology a)
    (cp : @Continuous _ _ _ U.topology p) (hp : ∀ x,μ.map (p x)=μ) :
    @Continuous _ _ _ T.topology (fun x => (a x).compQuasiMeasurePreserving (p x)
      (aeMapQMP hμν hνμ (hp x))) := by
  let : TopologicalSpace MM := T.topology
  let : TopologicalSpace NN := U.topology
  apply continuous_iff_seqContinuous.2
  intro f x hf
  apply (T.exactSequence _ _).2
  have tP := (U.exactSequence _ _).1 (cp.continuousAt.tendsto.comp hf)
  have tA := (T.exactSequence _ _).1 (ca.continuousAt.tendsto.comp hf)
  have h := tendstoInMeasure_moving_composition hμν hνμ hμν
    (fun n => (p (f n)).measurable) (p x).measurable (fun n => (hp (f n)).le) (hp x).le tP
    (fun n => (a (f n)).measurable) (a x).measurable tA
  apply TendstoInMeasure.congr _ _ h
  · intro n
    exact (AEEqFun.coeFn_compQuasiMeasurePreserving (a (f n)) (aeMapQMP hμν hνμ (hp (f n)))).symm
  · exact (AEEqFun.coeFn_compQuasiMeasurePreserving (a x) (aeMapQMP hμν hνμ (hp x))).symm

include hμν hνμ U in
set_option maxHeartbeats 2500000 in
/-- The full orbital group is Polish for the actual quotient topology
from every physical displacement, whenever the original compatible
continuous model has locally finite mass. -/
theorem orbital_polish_of_locally_finite :
    @PolishSpace QQ (physicalOrbitalTopology hμν hνμ mAct T.topology) ∧
    @IsTopologicalGroup QQ (physicalOrbitalTopology hμν hνμ mAct T.topology) _ := by
  let : TopologicalSpace MM := T.topology
  let : TopologicalSpace NN := U.topology
  let : TopologicalSpace QQ := physicalOrbitalTopology hμν hνμ mAct T.topology
  let : PolishSpace MM := T.polish
  let : PolishSpace NN := U.polish
  let : PolishSpace DD := physicalDisplacement_polish_under_localFinite hμν hνμ mAct T U
  let : IsTopologicalGroup MM := physical_LZero_isTopologicalGroup ν T
  have qO : IsOpenQuotientMap (qP : DD→QQ) :=
    physicalDisplacementProjection_openQuotient hμν hνμ mAct
  have cF : Continuous (fun c : QQ => c.val.forward) := qO.isQuotientMap.continuous_iff.2 (by
    have cc := (aeActionImage_continuous mAct T U).comp (continuous_subtype_val : Continuous (Subtype.val : DD→MM))
    convert cc using 1
    funext d
    exact (physicalDisplacementProjection_forward hμν hνμ mAct d).symm)
  let : T1Space QQ := t1Space_of_injective_of_continuous
    (fun _ _ e => Subtype.ext (PhysicalAEAuto.ext_forward hμν hνμ _ _ e)) cF
  let : SecondCountableTopology QQ := qO.secondCountableTopology
  have cI : Continuous (fun d : DD => (qP d).val.inverse) :=
    inverseCoordinate_continuous hμν hνμ mAct T U
  let m (p : DD×DD) : MM :=
    (p.1.val.compQuasiMeasurePreserving (qP p.2).val.forward
      (aeMapQMP hμν hνμ (qP p.2).val.map_forward))*p.2.val
  have em (p : DD×DD) : aeActionImage mAct (m p)=(qP p.1*qP p.2).val.forward :=
    compose_displacement hμν hνμ mAct (qP p.1).val (qP p.2).val
      (physicalDisplacementProjection_forward hμν hνμ mAct p.1)
      (physicalDisplacementProjection_forward hμν hνμ mAct p.2)
  let i (d : DD) : MM :=
    (d.val.compQuasiMeasurePreserving (qP d).val.inverse
      (aeMapQMP hμν hνμ (qP d).val.map_inverse))⁻¹
  have ei (d : DD) : aeActionImage mAct (i d)=((qP d)⁻¹).val.forward :=
    invert_displacement hμν hνμ mAct (qP d).val
      (physicalDisplacementProjection_forward hμν hνμ mAct d)
  have mC : Continuous m := by
    apply Continuous.mul
    · exact continuous_move_composition hμν hνμ T U (continuous_subtype_val.comp continuous_fst)
        (cF.comp (qO.continuous.comp continuous_snd)) (fun p => (qP p.2).val.map_forward)
    · exact continuous_subtype_val.comp continuous_snd
  have iC : Continuous i :=
    (continuous_move_composition hμν hνμ T U continuous_subtype_val cI
      (fun d => (qP d).val.map_inverse)).inv
  let m' (p : DD×DD) : DD := ⟨m p,qP p.1*qP p.2,em p⟩
  let i' (d : DD) : DD := ⟨i d,(qP d)⁻¹,ei d⟩
  have em' (p : DD×DD) : qP (m' p)=qP p.1*qP p.2 :=
    Subtype.ext (PhysicalAEAuto.ext_forward hμν hνμ _ _
      ((physicalDisplacementProjection_forward hμν hνμ mAct (m' p)).symm.trans (em p)))
  have ei' (d : DD) : qP (i' d)=(qP d)⁻¹ :=
    Subtype.ext (PhysicalAEAuto.ext_forward hμν hνμ _ _
      ((physicalDisplacementProjection_forward hμν hνμ mAct (i' d)).symm.trans (ei d)))
  have cMul : Continuous (fun p : QQ×QQ => p.1*p.2) := (qO.prodMap qO).isQuotientMap.continuous_iff.2 (by
    convert qO.continuous.comp (mC.subtype_mk (fun p => ⟨qP p.1*qP p.2,em p⟩)) using 1
    funext p
    exact (em' p).symm)
  have cInv : Continuous (fun q : QQ => q⁻¹) := qO.isQuotientMap.continuous_iff.2 (by
    convert qO.continuous.comp (iC.subtype_mk (fun d => ⟨(qP d)⁻¹,ei d⟩)) using 1
    funext d
    exact (ei' d).symm)
  let : ContinuousMul QQ := ⟨cMul⟩
  let : ContinuousInv QQ := ⟨cInv⟩
  let hG : IsTopologicalGroup QQ := ⟨⟩
  let : MetrizableSpace QQ := inferInstance
  exact ⟨InvariantsUniversality.Transport.RadialModels.OpenImage.polish_of_open_surjection
    qO.continuous qO.isOpenMap qO.surjective,hG⟩

end LocalFinite
end
end InvariantsUniversality.Transport.OrbitalAlgebra

public section
open Function Set Filter MeasureTheory Topology
open scoped MeasureTheory Topology ENNReal
namespace InvariantsUniversality.Transport.OrbitalAlgebra
open InvariantsUniversality.Transport.LocalCrossing
open InvariantsUniversality.Transport.RadialModels
open InvariantsUniversality.Transport.DisplacementTopology

section PrintedEndpoint
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

set_option maxHeartbeats 3500000 in
/-- Exact Corollary 14.6.5. The representation of the standard Borel
carrier uses its original type, measurable sets and action. The orbital
topology is the quotient of all actual a.e. displacements under every
finite equivalent reference, including any equivalent probability. -/
theorem printed_locally_finite_models
    (mAct : Measurable (fun p : G×X => p.1 • p.2)) (μ : Measure X) [SigmaFinite μ]
    (preserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) :
    (HasFiniteExpansionPatches (G:=G) μ ↔
      Nonempty (LocallyFiniteCompatibleActionTopology (G:=G) μ)) ∧
    (HasFiniteExpansionPatches (G:=G) μ ↔
      Nonempty (LocallyFiniteActionHost (G:=G) μ)) ∧
    ∃ (t : TopologicalSpace X) (p : @PolishSpace X t) (b : @BorelSpace X t _),
      let _ : TopologicalSpace X := t
      let _ : PolishSpace X := p
      let _ : BorelSpace X := b
      let _ := upgradeIsCompletelyMetrizable G
      ∀ (ν : Measure X) (fin : IsFiniteMeasure ν) (hμν : μ≪ν) (hνμ : ν≪μ),
        let _ : IsFiniteMeasure ν := fin
        ∃ T : PhysicalLZeroTopology (Y:=G) ν,
          (HasFiniteExpansionPatches (G:=G) μ ↔
            @PolishSpace (PhysicalOrbitFullGroup hμν hνμ mAct)
              (physicalOrbitalTopology hμν hνμ mAct T.topology) ∧
            @IsTopologicalGroup (PhysicalOrbitFullGroup hμν hνμ mAct)
              (physicalOrbitalTopology hμν hνμ mAct T.topology) _) := by
  classical
  have hh := printed_locally_finite_models_spatial_clauses mAct μ preserve
  refine ⟨hh.2.2.1,hh.2.2.2,?_⟩
  have hm : ∃ (t : TopologicalSpace X) (p : @PolishSpace X t) (_ : @BorelSpace X t _),
      HasFiniteExpansionPatches (G:=G) μ →
        @ContinuousSMul G X _ _ t ∧ @IsLocallyFiniteMeasure X _ t μ := by
    by_cases h : HasFiniteExpansionPatches (G:=G) μ
    · obtain ⟨M⟩ := hh.2.2.1.1 h
      exact ⟨M.topology,M.polish,M.borelSpace,fun _ => ⟨M.continuousAction,M.finite⟩⟩
    · obtain ⟨t,b,p⟩ := (inferInstance : StandardBorelSpace X).polish
      exact ⟨t,p,b,fun hh => (h hh).elim⟩
  obtain ⟨t,p,b,hLocal⟩ := hm
  refine ⟨t,p,b,?_⟩
  let : TopologicalSpace X := t
  let : PolishSpace X := p
  let : BorelSpace X := b
  let := upgradeIsCompletelyMetrizable X
  let := upgradeIsCompletelyMetrizable G
  intro _t _p _b _g ν fin hμν hνμ _fin
  let : IsFiniteMeasure ν := fin
  obtain ⟨T,E,mE,eE⟩ := exists_joint_borel_LZero_readout (Y:=G) ν
  refine ⟨T,?_⟩
  constructor
  · intro h
    let : ContinuousSMul G X := (hLocal h).1
    let : IsLocallyFiniteMeasure μ := (hLocal h).2
    cases isEmpty_or_nonempty X with
    | inr iX =>
      let : Nonempty X := iX
      obtain ⟨U⟩ := exists_physical_LZero_topology (Y:=X) ν
      exact orbital_polish_of_locally_finite hμν hνμ mAct T U
    | inl iX =>
      let : IsEmpty X := iX
      let Q := PhysicalOrbitFullGroup hμν hνμ mAct
      let : TopologicalSpace Q := physicalOrbitalTopology hμν hνμ mAct T.topology
      let : Subsingleton Q := ⟨fun a b => Subtype.ext (PhysicalAEAuto.ext_forward hμν hνμ _ _
        (AEEqFun.ext (Eventually.of_forall (fun x => isEmptyElim x))))⟩
      let : DiscreteTopology Q := Subsingleton.discreteTopology
      let : PolishSpace Q := by infer_instance
      let : ContinuousMul Q := ⟨continuous_of_discreteTopology⟩
      let : ContinuousInv Q := ⟨continuous_of_discreteTopology⟩
      exact ⟨inferInstance,⟨⟩⟩
  · rintro ⟨qP,qG⟩
    have h0 := printed_crossing_mass_finite_neighborhoods mAct μ preserve
    exact (h0.1.trans h0.2.1).1
      (orbital_polish_implies_local_involution_vanishing hμν hνμ mAct T E mE eE qP qG)

end PrintedEndpoint

#print axioms orbital_polish_of_locally_finite
#print axioms printed_locally_finite_models
end InvariantsUniversality.Transport.OrbitalAlgebra
