module
public import PrintedSimultaneousImprovement
import all PrintedSimultaneousImprovement
public import AnalyticQuotaStandard
public import CompactMoving
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Tactic.Linarith
public section
open Function MeasureTheory Filter Set Topology TopologicalSpace ProbabilityTheory MeasurableSpace
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.Transport.FiniteObservable
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.AnalyticQuota
open InvariantsUniversality.HKLColoring
noncomputable section

section CompactMass
variable {W : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]

omit [CompactSpace W] in
theorem closed_mass_usc (K : Set W) (hK : IsClosed K) :
    UpperSemicontinuous (fun p : ProbabilityMeasure W=>(p : Measure W).real K) := by
  intro p y hy
  have ht : 0<y-(p : Measure W).real K := sub_pos.mpr hy
  have h := eventually_measureReal_cthickening_lt_of_tendsto
    (tendsto_id (x:=𝓝 p)) hK (r:=fun _=>(0:ℝ)) tendsto_const_nhds ht
  have h0 : (p : Measure W).real K + (y - (p : Measure W).real K)=y := by linarith
  simpa only [id_eq,Metric.cthickening_zero,hK.closure_eq,h0] using h

omit [CompactSpace W] in
theorem moving_compact_mass_usc :
    UpperSemicontinuous (fun p : ProbabilityMeasure W×Compacts W=>(p.1 : Measure W).real p.2) := by
  rintro ⟨μ,K⟩ y hy
  have hK := K.isCompact.isClosed
  let r (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hR : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : 0<(y-(μ : Measure W).real K) := sub_pos.mpr hy
  have h := eventually_measureReal_cthickening_lt_of_tendsto
    (tendsto_const_nhds (x:=μ) (f:=atTop)) hK hR hp
  obtain ⟨n,hn⟩ := h.exists
  have hr : 0<r n := one_div_pos.2 (by positivity)
  have h0 : (μ : Measure W).real K+(y-(μ : Measure W).real K)=y := by linarith
  rw [h0] at hn
  have huv : ∀ᶠ (ν : ProbabilityMeasure W) in 𝓝 μ, (ν : Measure W).real (Metric.cthickening (r n) (K : Set W))<y :=
    closed_mass_usc _ Metric.isClosed_cthickening μ y hn
  have hks : (K : Set W)⊆Metric.thickening (r n) K := Metric.self_subset_thickening hr _
  have hkv : ∀ᶠ (L : Compacts W) in 𝓝 K, (L : Set W)⊆Metric.thickening (r n) K :=
    (Compacts.isOpen_subsets_of_isOpen Metric.isOpen_thickening).mem_nhds hks
  filter_upwards [continuous_fst.continuousAt.eventually huv,continuous_snd.continuousAt.eventually hkv]
    with p hq hp'
  exact ((ENNReal.toReal_mono (measure_ne_top (p.1 : Measure W) _)
    (measure_mono (hp'.trans (Metric.thickening_subset_cthickening _ _))))).trans_lt hq

omit [CompactSpace W] in
/-- The evaluations of a compact-metric probability law are measurable
for the original narrow Borel field. -/
theorem measurable_probability_eval {B : Set W} (hB : MeasurableSet B) :
    @Measurable (ProbabilityMeasure W) ℝ≥0∞ (borel _) _
      (fun p=>(p : Measure W) B) := by
  let : MeasurableSpace (ProbabilityMeasure W) := borel _
  let : BorelSpace (ProbabilityMeasure W) := ⟨rfl⟩
  have ge : (‹MeasurableSpace W›)=MeasurableSpace.generateFrom {F : Set W | IsClosed F} :=
    (BorelSpace.measurable_eq (α:=W)).trans borel_eq_generateFrom_isClosed
  induction B,hB using MeasurableSpace.induction_on_inter ge isPiSystem_isClosed with
  | empty =>
    simpa only [measure_empty] using (measurable_const (a:=(0:ℝ≥0∞)))
  | basic B hK =>
    have ms := (closed_mass_usc B hK).measurable.ennreal_ofReal
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ms
  | compl B hB ih =>
    have m : Measurable (fun p : ProbabilityMeasure W=>1-(p : Measure W) B) :=
      measurable_const.sub ih
    simpa only [measure_compl hB (measure_ne_top _ _),measure_univ] using m
  | iUnion B hd mh ih =>
    simpa only [measure_iUnion hd mh] using Measurable.tsum ih

end CompactMass
#print axioms moving_compact_mass_usc
#print axioms measurable_probability_eval
end
end InvariantsUniversality.Transport.SeparateAccuracies

public section
open Function MeasureTheory Filter Set Topology TopologicalSpace MeasurableSpace
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.SeparateAccuracies
noncomputable section

section CompactGraph
variable {V D : Type*} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
  [MetricSpace D] [CompactSpace D]

/-- Full projected compact-hit Borelness for a closed graph over an
arbitrary topological parameter. This recovers the exact compact-valued
input consumed by the already proved 7.3.2 quotient selection. -/
theorem compactFamily_measurable_of_isClosed_graph
    (C : V→Compacts D) (hc : IsClosed {p : V×D | p.2∈(C p.1 : Set D)}) :
    @Measurable V (Compacts D) _ (borel _) C := by
  let : MeasurableSpace (Compacts D) := borel _
  have hCL (F : Set D) (hF : IsClosed F) :
      IsClosed {z : V | ((C z : Set D)∩F).Nonempty} := by
    have G := isClosedMap_fst_of_compactSpace
      ({p : V×D | p.2∈(C p.1 : Set D)}∩Prod.snd ⁻¹' F)
      (hc.inter (hF.preimage continuous_snd))
    convert G using 1
    ext x
    constructor
    · rintro ⟨y,hy,hF⟩
      exact ⟨(x,y),⟨hy,hF⟩,rfl⟩
    · rintro ⟨⟨x',y⟩,⟨hy,hF⟩,rfl⟩
      exact ⟨y,hy,hF⟩
  have hOP (U : Set D) (hU : IsOpen U) :
      MeasurableSet {z : V | ((C z : Set D)∩U).Nonempty} := by
    obtain ⟨F,cl,_,he,_⟩ := hU.exists_iUnion_isClosed
    rw [← he]
    have eq : {z : V | ((C z : Set D)∩⋃ n,F n).Nonempty} =
        ⋃ n,{z : V | ((C z : Set D)∩F n).Nonempty} := by
      ext z
      constructor
      · rintro ⟨y,hC,hu⟩
        obtain ⟨n,hn⟩ := mem_iUnion.1 hu
        exact mem_iUnion.2 ⟨n,y,hC,hn⟩
      · intro hz
        obtain ⟨n,y,hC,hn⟩ := mem_iUnion.1 hz
        exact ⟨y,hC,mem_iUnion.2 ⟨n,hn⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun n => (hCL _ (cl n)).measurableSet
  have hSubset (U : Set D) (hU : IsOpen U) :
      MeasurableSet {z : V | (C z : Set D)⊆U} := by
    have he : {z : V | (C z : Set D)⊆U}={z : V | ((C z : Set D)∩Uᶜ).Nonempty}ᶜ := by
      ext z
      constructor
      · intro h
        rintro ⟨x,hx,hn⟩
        exact hn (h hx)
      · intro h x hx
        by_contra hx'
        exact h ⟨x,hx,hx'⟩
    rw [he]
    exact (hCL _ hU.isClosed_compl).measurableSet.compl
  change @Measurable V (Compacts D) _ (borel _) C
  rw [(Compacts.isTopologicalBasis (α:=D)).borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro U ⟨u,⟨fu,ou⟩,rfl⟩
  have eq : C ⁻¹' {K : Compacts D | (K : Set D)⊆⋃₀ u ∧
      ∀ V0∈u,((K : Set D)∩V0).Nonempty} =
      {z : V | (C z : Set D)⊆⋃₀ u} ∩ ⋂ (U0 : u),
        {z : V | ((C z : Set D)∩U0.val).Nonempty} := by
    ext z
    simp only [preimage_ofPred_eq,mem_ofPred_eq,mem_inter_iff,mem_iInter,Subtype.forall]
  rw [eq]
  let : Countable u := fu.countable.to_subtype
  exact (hSubset _ (isOpen_sUnion ou)).inter
    (MeasurableSet.iInter (fun U0 : u=>hOP _ (ou _ U0.property)))

end CompactGraph

section ActualThreshold
variable {W D : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
  [MetricSpace D] [CompactSpace D]
  (m : D→ProbabilityMeasure W) (hm : Continuous m)

include hm in
omit [CompactSpace W] [CompactSpace D] in
theorem closed_compact_threshold_graph (α : ℝ≥0∞) (ha : α≠∞) :
    IsClosed {p : Compacts W×D | α≤(m p.2 : Measure W) p.1} := by
  have usc := (moving_compact_mass_usc (W:=W)).comp ((hm.comp continuous_snd).prodMk continuous_fst)
  convert usc.isClosed_preimage α.toReal using 1
  ext p
  change α≤(m p.2 : Measure W) p.1 ↔ α.toReal≤((m p.2 : Measure W) p.1).toReal
  exact (ENNReal.toReal_le_toReal ha (measure_ne_top (m p.2 : Measure W) _)).symm

include hm in
def compactThreshold (α : ℝ≥0∞) (ha : α≠∞) (K : Compacts W) : Compacts D :=
  ⟨{d | α≤(m d : Measure W) K},
    ((closed_compact_threshold_graph m hm α ha).preimage (continuous_const.prodMk continuous_id)).isCompact⟩

include hm in
omit [CompactSpace W] in
theorem measurable_compactThreshold (α : ℝ≥0∞) (ha : α≠∞) :
    @Measurable (Compacts W) (Compacts D) (borel _) (borel _) (compactThreshold m hm α ha) := by
  let : MeasurableSpace (Compacts W) := borel _
  let : BorelSpace (Compacts W) := ⟨rfl⟩
  apply compactFamily_measurable_of_isClosed_graph
  convert closed_compact_threshold_graph m hm α ha using 1
  ext p
  simp only [compactThreshold,Compacts.coe_mk,mem_ofPred_eq]

omit [CompactSpace W] in
theorem mem_compactThreshold (α : ℝ≥0∞) (ha : α≠∞) (K : Compacts W) (d : D) :
    d∈(compactThreshold m hm α ha K : Set D) ↔ α≤(m d : Measure W) K := by
  simp only [compactThreshold,Compacts.coe_mk,mem_ofPred_eq]

end ActualThreshold
#print axioms measurable_compactThreshold
end
end InvariantsUniversality.Transport.SeparateAccuracies

public section
open Function MeasureTheory Filter Set Topology TopologicalSpace ProbabilityTheory MeasurableSpace
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.AnalyticQuota
open InvariantsUniversality.HKLColoring
noncomputable section
variable {A W D : Type*} [MeasurableSpace A] [StandardBorelSpace A]
  [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
  [MetricSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]

def CompactColumnCover (E : Setoid A) (K : ℕ→A→Compacts W)
    (Q : Set (Measure W)) (α : ℝ≥0∞) : Prop :=
  ∃ j : ℕ→ℕ, ∃ B : ℕ→Set A, (∀ n,MeasurableSet (B n)) ∧ (∀ a,∃ n,a∈B n) ∧
    ∀ k a (n : ℕ) (v : Fin n→A), (∀ i,E.r a (v i) ∧ v i∈B k) →
      ∃ q∈Q,∀ i,α≤q (K (j k) (v i) : Set W)

omit [StandardBorelSpace A] [MetricSpace W] [CompactSpace W] [BorelSpace W] in
theorem measurable_kernel_section (T : Kernel A W) [IsSFiniteKernel T]
    (S : Set (A×W)) (hS : MeasurableSet S) :
    Measurable (fun a=>T a (JointSection S a)) := by
  classical
  have h : Measurable (fun a => ∫⁻ w, S.indicator (fun _=>(1:ℝ≥0∞)) (a,w) ∂T a) :=
    (measurable_const.indicator hS).lintegral_kernel_prod_right' (κ:=T)
  convert h using 1
  funext a
  have he : (fun w=>S.indicator (fun _=>(1:ℝ≥0∞)) (a,w))=
      (JointSection S a).indicator (fun _=>1) := rfl
  rw [he,lintegral_indicator (measurable_jointSection hS a),lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]

omit [CompactSpace W] [MeasurableSpace W] [BorelSpace W] in
theorem compact_incidence_closed :
    IsClosed {p : W×Compacts W | p.1∈(p.2 : Set W)} := by
  rw [← isOpen_compl_iff]
  have mc : Continuous (fun p : W×Compacts W=>(({p.1} : Compacts W),p.2)) :=
    (Compacts.continuous_singleton.comp continuous_fst).prodMk continuous_snd
  convert (Compacts.isOpen_setOfPred_disjoint_coe (α:=W)).preimage mc using 1
  ext p
  simp [Set.disjoint_singleton_left]

omit [StandardBorelSpace A] in
theorem measurable_compact_column_incidence (k : A→Compacts W)
    (mk : @Measurable A (Compacts W) _ (borel _) k) :
    MeasurableSet {p : A×W | p.2∈(k p.1 : Set W)} := by
  let : MeasurableSpace (Compacts W) := borel _
  let : BorelSpace (Compacts W) := ⟨rfl⟩
  exact ((measurable_snd.prodMk (mk.comp measurable_fst)) (compact_incidence_closed (W:=W)).measurableSet)

set_option maxHeartbeats 1700000 in
omit [CompactSpace W] in
theorem assignment_from_compact_good_cover
    (E : Setoid A) (mE : MeasurableSet (graphOf E))
    (S : Set (A×W)) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,E.r a b → JointSection S a=JointSection S b)
    (K : ℕ→A→Compacts W) (mK : ∀ j,@Measurable A (Compacts W) _ (borel _) (K j))
    (part : ∀ j a, (K j a : Set W)⊆JointSection S a)
    (m : D→ProbabilityMeasure W) (hm : Continuous m)
    (Q : Set (Measure W)) (hQ : Q=range (fun d=>(m d : Measure W)))
    (α : ℝ≥0∞) (aFin : α≠∞)
    (cov : CompactColumnCover E K Q α) :
    ∃ c : Assignment E Q,∀ a,α≤score S E Q c a := by
  classical
  obtain ⟨j,B,mB,cover,good⟩ := cov
  let : MeasurableSpace (Compacts W) := borel _
  let : BorelSpace (Compacts W) := ⟨rfl⟩
  let : MeasurableSpace (ProbabilityMeasure W) := borel _
  let : BorelSpace (ProbabilityMeasure W) := ⟨rfl⟩
  let C (k : ℕ) (a : A) : Compacts D := compactThreshold m hm α aFin (K (j k) a)
  have mc (k : ℕ) : @Measurable A (Compacts D) _ (borel _) (C k) :=
    (measurable_compactThreshold m hm α aFin).comp (mK (j k))
  have first (k : ℕ) :
      ∃ p : A→D, Measurable p ∧ (∀ a b,E.r a b→p a=p b) ∧
        ∀ a∈B k, α≤(m (p a) : Measure W) (K (j k) a : Set W) := by
    let Costs : ℕ→A→Compacts D := fun _=>C k
    let Active : ℕ→Set A := fun _=>B k
    have F := finite_tests_on_standard_borel_quotient E mE Costs Active (fun _=>mc k) (fun _=>mB k)
    obtain ⟨p,mp,ip,ap⟩ := F.2 (by
      intro a n v hv
      obtain ⟨q,hq,hK⟩ := good k a n (fun i=>(v i).2) hv
      rw [hQ] at hq
      obtain ⟨d,rfl⟩ := hq
      refine ⟨d,mem_iInter.2 fun i=>?_⟩
      exact (mem_compactThreshold m hm α aFin _ _).2 (hK i))
    exact ⟨p,mp,ip,fun a ha=>(mem_compactThreshold m hm α aFin _ _).1 (ap 0 a ha)⟩
  choose p mp ip ap using first
  let laws (k : ℕ) : Kernel A W :=
    ⟨fun a=>(m (p k a) : Measure W),
      Measure.measurable_of_measurable_coe _ (fun _ hT =>
        (measurable_probability_eval hT).comp (hm.measurable.comp (mp k)))⟩
  have laws_at (k : ℕ) (a : A) : laws k a=(m (p k a) : Measure W) := rfl
  let : ∀ k, IsMarkovKernel (laws k) := fun k=>⟨fun a=>by rw [laws_at];infer_instance⟩
  let g (a : A) (k : ℕ) := α≤laws k a (JointSection S a)
  have mg (k : ℕ) : MeasurableSet {a | g a k} :=
    measurableSet_le measurable_const (measurable_kernel_section (laws k) S mS)
  have ge (a : A) : ∃ k,g a k := by
    obtain ⟨k,hk⟩ := cover a
    exact ⟨k,(ap k a hk).trans (measure_mono (part _ _))⟩
  let n (a : A) := Nat.find (ge a)
  have mn : Measurable n := measurable_find ge mg
  have ni {a b : A} (e : E.r a b) : n a=n b := by
    apply Nat.find_congr'
    intro k
    change α≤laws k a (JointSection S a) ↔ α≤laws k b (JointSection S b)
    rw [laws_at,laws_at,ip k a b e,hS e]
  let C0 : Kernel A W :=
    ⟨fun a=>laws (n a) a,Measure.measurable_of_measurable_coe _ (fun s ms=>by
      have hf : Measurable (fun p : ℕ×A=>laws p.1 p.2 s) :=
        measurable_from_prod_countable_right fun k=>(laws k).measurable_coe ms
      exact hf.comp (mn.prodMk measurable_id))⟩
  have c0 (a : A) : C0 a=laws (n a) a := rfl
  have C0Q (a : A) : C0 a∈Q := by
    rw [c0,laws_at,hQ]
    exact mem_range_self _
  have C0I {a b : A} (e : E.r a b) : C0 a=C0 b := by
    rw [c0,c0,ni e,laws_at,laws_at,ip _ a b e]
  refine ⟨⟨C0,C0Q,fun {_ _} e=>C0I e⟩,fun a=>?_⟩
  change α≤C0 a (JointSection S a)
  rw [c0]
  exact Nat.find_spec (ge a)

omit [StandardBorelSpace A] in
theorem compact_good_cover_from_assignment
    (E : Setoid A) (S : Set (A×W))
    (K : ℕ→A→Compacts W) (mK : ∀ j,@Measurable A (Compacts W) _ (borel _) (K j))
    (nest : ∀ a,Monotone (fun n=>(K n a : Set W)))
    (exhausts : ∀ a,JointSection S a=⋃ j,(K j a : Set W))
    (Q : Set (Measure W)) (prob : ∀ q∈Q,q univ=1)
    (α : ℝ≥0∞) (c : Assignment E Q) (h : ∀ a,α<score S E Q c a) :
    CompactColumnCover E K Q α := by
  let B (n : ℕ) := {a : A | α≤c.law a (K n a : Set W)}
  let : IsMarkovKernel c.law := ⟨fun a=>⟨prob _ (c.valid a)⟩⟩
  refine ⟨id,B,?_,?_,?_⟩
  · intro n
    exact measurableSet_le measurable_const
      (measurable_kernel_section c.law _ (measurable_compact_column_incidence (K n) (mK n)))
  · intro a
    have hp := h a
    change α<c.law a (JointSection S a) at hp
    rw [exhausts a,(nest a).measure_iUnion] at hp
    obtain ⟨n,hn⟩ := lt_iSup_iff.1 hp
    exact ⟨n,hn.le⟩
  · intro k a n v hv
    refine ⟨c.law a,c.valid a,fun i=>?_⟩
    rw [c.invariant (hv i).1]
    exact (hv i).2

#print axioms assignment_from_compact_good_cover
#print axioms compact_good_cover_from_assignment
end
end InvariantsUniversality.Transport.SeparateAccuracies

public section
open Function MeasureTheory Filter Set Topology TopologicalSpace MeasurableSpace
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.HKLColoring
noncomputable section
variable {A W D : Type*} [MeasurableSpace A] [StandardBorelSpace A]
  [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
  [MetricSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]

def CoverLevels (E : Setoid A) (K : ℕ→A→Compacts W)
    (Q : Set (Measure W)) : Set ℝ≥0∞ :=
  {r | 0<r ∧ r<1 ∧ CompactColumnCover E K Q r}

theorem compact_cover_levels_eq_uniform_value
    (E : Setoid A) (mE : MeasurableSet (graphOf E))
    (S : Set (A×W)) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,E.r a b → JointSection S a=JointSection S b)
    (K : ℕ→A→Compacts W) (mK : ∀ j,@Measurable A (Compacts W) _ (borel _) (K j))
    (nest : ∀ a,Monotone (fun n=>(K n a : Set W)))
    (exhausts : ∀ a,JointSection S a=⋃ j,(K j a : Set W))
    (m : D→ProbabilityMeasure W) (hm : Continuous m)
    (Q : Set (Measure W)) (hQ : Q=range (fun d=>(m d : Measure W))) :
    (⨆ c : Assignment E Q,uniformScore S E Q c) =
      sSup (insert 0 (CoverLevels E K Q)) := by
  let tv := ⨆ c : Assignment E Q,uniformScore S E Q c
  let cv := sSup (insert 0 (CoverLevels E K Q))
  change tv=cv
  have prob (q : Measure W) (hq : q∈Q) : q univ=1 := by
    rw [hQ] at hq
    obtain ⟨d,rfl⟩ := hq
    exact measure_univ
  have part (j : ℕ) (a : A) : (K j a : Set W)⊆JointSection S a := by
    rw [exhausts a]
    exact subset_iUnion (fun n=>(K n a : Set W)) j
  have tv1 : tv≤1 := iSup_le fun _=>min_le_left _ _
  apply le_antisymm
  · by_contra! h
    obtain ⟨α,hc,ht⟩ := exists_between h
    have ap : 0<α := bot_le.trans_lt hc
    have al : α<1 := ht.trans_le tv1
    obtain ⟨c,hh⟩ := lt_iSup_iff.1 ht
    have pass (a : A) : α<score S E Q c a :=
      hh.trans_le ((min_le_right _ _).trans (iInf_le _ a))
    have good := compact_good_cover_from_assignment E S K mK nest exhausts Q prob α c pass
    exact (not_lt_of_ge (le_sSup (show α∈insert 0 (CoverLevels E K Q) from Or.inr ⟨ap,al,good⟩))) hc
  · apply sSup_le
    rintro α (rfl|⟨_,al,h⟩)
    · exact bot_le
    · obtain ⟨c,hc⟩ := assignment_from_compact_good_cover E mE S mS hS K mK part
        m hm Q hQ α (ne_of_lt (al.trans ENNReal.one_lt_top)) h
      have wh : uniformScore S E Q c≤tv :=
        le_iSup (fun c : Assignment E Q=>uniformScore S E Q c) c
      exact (le_min al.le (le_iInf hc)).trans wh

theorem arithmetic_separate_threshold (j : ℕ) (hj : 2≤j) :
    0<1-(j:ℝ≥0∞)⁻¹ ∧ 1-(j:ℝ≥0∞)⁻¹<1 := by
  have jl : (1:ℝ≥0∞)<j := by
    simpa only [Nat.cast_one] using (Nat.cast_lt (α:=ℝ≥0∞)).2 (show (1:ℕ)<j by omega)
  have ji : 0<(j:ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  have jlt : (j:ℝ≥0∞)⁻¹<1 := by simpa using ENNReal.inv_lt_inv.2 jl
  refine ⟨tsub_pos_iff_lt.2 jlt,?_⟩
  have jltTop : (j:ℝ≥0∞)⁻¹≠∞ := (jlt.trans ENNReal.one_lt_top).ne
  apply (ENNReal.toReal_lt_toReal (ne_of_lt ((tsub_le_self (a:=(1:ℝ≥0∞)) (b:=(j:ℝ≥0∞)⁻¹)).trans_lt
    ENNReal.one_lt_top)) ENNReal.one_ne_top).1
  rw [ENNReal.toReal_sub_of_le jlt.le ENNReal.one_ne_top,ENNReal.toReal_one]
  exact sub_lt_self _ (ENNReal.toReal_pos ji.ne' jltTop)

theorem arithmetic_separate_threshold_tends_one :
    Tendsto (fun n : ℕ=>(1:ℝ≥0∞)-((n+2:ℕ):ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ=>((n+2:ℕ):ℝ≥0∞)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 2)
  have hi : Tendsto (fun n : ℕ=>((n+2:ℕ):ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    by simpa only [ENNReal.inv_top] using tendsto_inv_iff.2 h0
  simpa only [Function.comp_def,tsub_zero] using (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp hi

#print axioms compact_cover_levels_eq_uniform_value
end
end InvariantsUniversality.Transport.SeparateAccuracies

public section
open Function MeasureTheory Filter Set Topology TopologicalSpace ProbabilityTheory MeasurableSpace
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SharpRepair
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.HKLColoring
noncomputable section
variable {A W : Type*} [MeasurableSpace A] [StandardBorelSpace A]
  [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]

structure SeparateAccuracyResult
    (E : Setoid A) (S : Set (A×W)) (K : ℕ→A→Compacts W)
    (Q : Set (Measure W)) : Prop where
  best : ∃ c : Assignment E Q, uniformScore S E Q c = sSup (insert 0 (CoverLevels E K Q))
  full : (∃ c : Assignment E Q, ∀ a,score S E Q c a=1) ↔
    ∀ j : ℕ,2≤j → CompactColumnCover E K Q (1-(j:ℝ≥0∞)⁻¹)

theorem separate_accuracy_result_of_simultaneous_improvement
    (E : Setoid A) (mE : MeasurableSet (graphOf E))
    (S : Set (A×W)) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,E.r a b → JointSection S a=JointSection S b)
    (K : ℕ→A→Compacts W) (mK : ∀ j,@Measurable A (Compacts W) _ (borel _) (K j))
    (nest : ∀ a,Monotone (fun n=>(K n a : Set W)))
    (exhausts : ∀ a,JointSection S a=⋃ j,(K j a : Set W))
    (Q B : Set (Measure W))
    (compactQ : IsCompact {p : ProbabilityMeasure W | (p : Measure W)∈Q})
    (prob : ∀ q∈Q,q univ=1)
    (uniform : ImprovementResult E S Q B) :
    SeparateAccuracyResult E S K Q := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω:=W)
  let O := {p : LevyProkhorov (ProbabilityMeasure W) | (e.symm p : Measure W)∈Q}
  have hO : IsCompact O := by
    have he : e '' {p : ProbabilityMeasure W | (p : Measure W)∈Q}=O := by
      ext p
      constructor
      · rintro ⟨u,hu,rfl⟩
        change (e.symm (e u) : Measure W)∈Q
        rwa [e.symm_apply_apply]
      · intro h
        exact ⟨e.symm p,h,e.apply_symm_apply _⟩
    rw [← he]
    exact compactQ.image e.continuous
  let D := ↥O
  let : CompactSpace D := isCompact_iff_compactSpace.1 hO
  let : MeasurableSpace D := borel _
  let : BorelSpace D := ⟨rfl⟩
  let m (p : D) : ProbabilityMeasure W := e.symm p.val
  have hm : Continuous m := e.symm.continuous.comp continuous_subtype_val
  have hQ : Q=range (fun d=>(m d : Measure W)) := by
    ext q
    constructor
    · intro h
      let p : ProbabilityMeasure W := ⟨q,⟨prob q h⟩⟩
      have hp : e p∈O := by change (e.symm (e p) : Measure W)∈Q; rwa [e.symm_apply_apply]
      refine ⟨⟨e p,hp⟩,?_⟩
      change (e.symm (e p) : Measure W)=q
      rw [e.symm_apply_apply]
      rfl
    · rintro ⟨d,rfl⟩
      exact d.property
  let v := sSup (insert 0 (CoverLevels E K Q))
  have hV := compact_cover_levels_eq_uniform_value E mE S mS hS K mK nest exhausts m hm Q hQ
  have vb : v≤1 := by
    change sSup (insert 0 (CoverLevels E K Q))≤1
    rw [← hV]
    exact iSup_le (fun _=>min_le_left _ _)
  obtain ⟨best,hbest⟩ := uniform.uniform
  have fullbest : uniformScore S E Q best=v := hbest.trans hV
  refine ⟨⟨best,fullbest⟩,?_⟩
  constructor
  · rintro ⟨c,hc⟩ j hj
    exact compact_good_cover_from_assignment E S K mK nest exhausts Q prob _ c
      (fun a=> (arithmetic_separate_threshold j hj).2.trans_eq (hc a).symm)
  · intro h
    have hv (n : ℕ) : (1:ℝ≥0∞)-((n+2:ℕ):ℝ≥0∞)⁻¹≤v := by
      have hn : 2≤n+2 := by omega
      have t := arithmetic_separate_threshold (n+2) hn
      exact le_sSup (show 1-((n+2:ℕ):ℝ≥0∞)⁻¹∈insert 0 (CoverLevels E K Q)
        from Or.inr ⟨t.1,t.2,h (n+2) hn⟩)
    have hv1 : v=1 := vb.antisymm (le_of_tendsto' arithmetic_separate_threshold_tends_one hv)
    refine ⟨best,fun a=>?_⟩
    have hlow : 1≤score S E Q best a := by
      rw [← hv1,← fullbest]
      exact (min_le_right _ _).trans (iInf_le _ a)
    exact ((measure_mono (subset_univ _)).trans_eq (prob _ (best.valid a))).antisymm hlow

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem printed_separate_accuracies_first_band
    (E : Setoid A) (mE : MeasurableSet (graphOf E))
    (S : Set (A×(X×Y))) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,E.r a b → JointSection S a=JointSection S b)
    (K : ℕ→A→Compacts (X×Y)) (mK : ∀ j,@Measurable A (Compacts (X×Y)) _ (borel _) (K j))
    (nest : ∀ a,Monotone (fun n=>(K n a : Set (X×Y))))
    (exhausts : ∀ a,JointSection S a=⋃ j,(K j a : Set (X×Y)))
    (B : PositiveNormClosedMeasureIdeal (X×Y)) (μ : Measure X) [IsProbabilityMeasure μ]
    (p : Measure (X×Y)) [IsFiniteMeasure p] (pB : p∈B.laws) (pμ : p.fst=μ)
    (compactQ : IsCompact {p : ProbabilityMeasure (X×Y) | (p : Measure (X×Y)).fst=μ ∧ (p : Measure (X×Y))∈B.laws}) :
    SeparateAccuracyResult E S K {p | p.fst=μ ∧ p∈B.laws} := by
  apply separate_accuracy_result_of_simultaneous_improvement E mE S mS hS K mK nest exhausts
    _ B.laws compactQ
  · rintro q ⟨hq,_⟩
    rw [← Measure.fst_univ,hq,measure_univ]
  · exact printed_simultaneous_improvement_fixed_first_normClosedIdeal E S mS hS B μ p pB pμ

theorem printed_separate_accuracies_two_marginals
    (E : Setoid A) (mE : MeasurableSet (graphOf E))
    (S : Set (A×(X×Y))) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,E.r a b → JointSection S a=JointSection S b)
    (K : ℕ→A→Compacts (X×Y)) (mK : ∀ j,@Measurable A (Compacts (X×Y)) _ (borel _) (K j))
    (nest : ∀ a,Monotone (fun n=>(K n a : Set (X×Y))))
    (exhausts : ∀ a,JointSection S a=⋃ j,(K j a : Set (X×Y)))
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hd : ∀ a,physicalRepairDepth (JointSection S a)≠∞)
    (compactQ : IsCompact {p : ProbabilityMeasure (X×Y) |
      (p : Measure (X×Y)).fst=μ ∧ (p : Measure (X×Y)).snd=ν}) :
    SeparateAccuracyResult E S K {p | p.fst=μ ∧ p.snd=ν} := by
  apply separate_accuracy_result_of_simultaneous_improvement E mE S mS hS K mK nest exhausts
    _ univ compactQ
  · rintro q ⟨hq,_⟩
    rw [← Measure.fst_univ,hq,measure_univ]
  · exact printed_simultaneous_improvement_two_marginals E S mS hS μ ν hd

local instance fairTapeMetric : MetricSpace FairTape :=
  TopologicalSpace.metrizableSpaceMetric FairTape

theorem printed_separate_accuracies_fair_difference
    (E : Setoid A) (mE : MeasurableSet (graphOf E))
    (S : Set (A×FairTape)) (mS : MeasurableSet S)
    (hS : ∀ ⦃a b⦄,E.r a b → JointSection S a=JointSection S b)
    (K : ℕ→A→Compacts (FairTape×FairTape))
    (mK : ∀ j,@Measurable A (Compacts (FairTape×FairTape)) _ (borel _) (K j))
    (nest : ∀ a,Monotone (fun n=>(K n a : Set (FairTape×FairTape))))
    (exhausts : ∀ a,xorDifference ⁻¹' JointSection S a=⋃ j,(K j a : Set (FairTape×FairTape)))
    (compactQ : IsCompact {p : ProbabilityMeasure (FairTape×FairTape) |
      (p : Measure (FairTape×FairTape)).fst=fair ℕ ∧ (p : Measure (FairTape×FairTape)).snd=fair ℕ}) :
    let R := (fun z : A×(FairTape×FairTape)=>(z.1,xorDifference z.2)) ⁻¹' S
    SeparateAccuracyResult E R K {p | p.fst=fair ℕ ∧ p.snd=fair ℕ} := by
  intro R
  have mR : MeasurableSet R :=
    (measurable_fst.prodMk (measurable_xorDifference.comp measurable_snd)) mS
  have hR {a b : A} (he : E.r a b) : JointSection R a=JointSection R b := by
    change xorDifference ⁻¹' JointSection S a=xorDifference ⁻¹' JointSection S b
    rw [hS he]
  apply separate_accuracy_result_of_simultaneous_improvement E mE R mR
    (fun {_ _} he=>hR he) K mK nest exhausts _ univ compactQ
  · rintro q ⟨hq,_⟩
    rw [← Measure.fst_univ,hq,measure_univ]
  · exact printed_simultaneous_improvement_fair_difference E S mS hS

#print axioms printed_separate_accuracies_first_band
#print axioms printed_separate_accuracies_two_marginals
#print axioms printed_separate_accuracies_fair_difference
end
end InvariantsUniversality.Transport.SeparateAccuracies
