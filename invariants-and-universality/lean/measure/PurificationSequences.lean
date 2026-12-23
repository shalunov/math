module
public import PurificationGeometry
import all PurificationGeometry
public import PackingFiniteAndAtomic
import all PackingFiniteAndAtomic
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public section
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

variable {K : Type*} [mK : MeasurableSpace K]

/-- Under uniform domination, convergence on a generating ring (containing
the whole space) really gives convergence on every measurable event. -/
theorem dominated_measure_real_tendsto_of_ring (ν : Measure K) [IsFiniteMeasure ν]
    {L : Set (Set K)} (hL : IsSetRing L) (hUniv : univ∈L) (hGen : mK=MeasurableSpace.generateFrom L)
    (a : ℕ→Measure K) (b : Measure K) (ha : ∀ n, a n≤ν) (hb : b≤ν)
    (h : ∀ C∈L, Tendsto (fun n => (a n).real C) atTop (𝓝 (b.real C)))
    {C : Set K} (hC : MeasurableSet C) :
    Tendsto (fun n => (a n).real C) atTop (𝓝 (b.real C)) := by
  classical
  letI (n : ℕ) : IsFiniteMeasure (a n) := isFiniteMeasure_of_le _ (ha n)
  letI : IsFiniteMeasure b := isFiniteMeasure_of_le _ hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hE : 0<ENNReal.ofReal (ε/3) := ENNReal.ofReal_pos.mpr (by linarith)
  have hCover : ∃ D : Set (Set K), D.Countable ∧ D⊆L ∧ ν (⋃₀ D)ᶜ=0 :=
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr hUniv,by simp⟩
  obtain ⟨D,hD,hδ⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing hL hCover hGen hC hE
  have hDm : MeasurableSet D := by rw [hGen]; exact MeasurableSpace.measurableSet_generateFrom hD
  have hδR : (ν (D∆C)).toReal<ε/3 := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hδ
    simpa only [ENNReal.toReal_ofReal (by linarith : 0≤ε/3)] using hh
  have hBound (q : Measure K) [IsFiniteMeasure q] (hq : q≤ν) :
      dist (q.real D) (q.real C)≤(ν (D∆C)).toReal := by
    rw [Real.dist_eq]
    exact (abs_measureReal_sub_le_measureReal_symmDiff hDm.nullMeasurableSet hC.nullMeasurableSet).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (hq _))
  filter_upwards [Metric.tendsto_nhds.mp (h D hD) (ε/3) (by linarith)] with n hn
  have ha' := hBound (a n) (ha n)
  have hb' := hBound b hb
  have hTri := dist_triangle4 ((a n).real C) ((a n).real D) (b.real D) (b.real C)
  rw [dist_comm ((a n).real C) ((a n).real D)] at hTri
  linarith

/-- Integrating any bounded original measurable function against a
uniformly dominated setwise convergent sequence. -/
theorem dominated_setwise_lintegral_toReal_tendsto (ν : Measure K) [IsFiniteMeasure ν]
    (a : ℕ→Measure K) (b : Measure K) (ha : ∀ n, a n≤ν) (hb : b≤ν)
    (h : ∀ C, MeasurableSet C → Tendsto (fun n => (a n).real C) atTop (𝓝 (b.real C)))
    (f : K→ℝ≥0∞) (hf : Measurable f) (hfB : ∀ x, f x≤1) :
    Tendsto (fun n => (∫⁻ x,f x ∂a n).toReal) atTop (𝓝 (∫⁻ x,f x ∂b).toReal) := by
  letI (n : ℕ) : IsFiniteMeasure (a n) := isFiniteMeasure_of_le _ (ha n)
  letI : IsFiniteMeasure b := isFiniteMeasure_of_le _ hb
  let g := SimpleFunc.eapprox f
  have hG (n : ℕ) : ⇑(g n)≤f := fun x => by
    rw [← SimpleFunc.iSup_eapprox_apply hf x]
    exact le_iSup (fun n => SimpleFunc.eapprox f n x) n
  have hFin (q : Measure K) [IsFiniteMeasure q] : (∫⁻ x,f x ∂q)≠∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top q univ)
    simpa using (lintegral_mono (μ := q) hfB)
  have hFinG (q : Measure K) [IsFiniteMeasure q] (j : ℕ) :
      (∫⁻ x,g j x ∂q)≠∞ := ne_top_of_le_ne_top (hFin q) (lintegral_mono (hG j))
  have ht' (C : Set K) (hC : MeasurableSet C) :
      Tendsto (fun n => a n C) atTop (𝓝 (b C)) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h C hC)
    simpa only [Function.comp_def,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
  have hg (j : ℕ) :
      Tendsto (fun n => (∫⁻ x,g j x ∂a n).toReal) atTop (𝓝 (∫⁻ x,g j x ∂b).toReal) := by
    apply (ENNReal.tendsto_toReal (hFinG b j)).comp
    have he (q : Measure K) : (∫⁻ x,g j x ∂q)=
        ∑ v∈(g j).range,v*q ((g j) ⁻¹' {v}) :=
      (g j).lintegral_eq_lintegral q
    have hs : (fun n => ∫⁻ x,g j x ∂a n)=(fun n => ∑ v∈(g j).range,v*a n ((g j) ⁻¹' {v})) :=
      funext fun n => he (a n)
    rw [hs,he b]
    apply tendsto_finsetSum
    intro v hv
    have h_v : v ≠ ∞ := by
      obtain ⟨x,hx⟩ := SimpleFunc.mem_range.mp hv
      rw [← hx]
      exact ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞)≠∞) ((hG j x).trans (hfB x))
    exact ENNReal.Tendsto.const_mul (ht' _ ((g j).measurableSet_preimage _)) (Or.inr h_v)
  have hGmono : Monotone (fun n => (g n).lintegral ν) :=
    fun a b hab => SimpleFunc.lintegral_mono (SimpleFunc.monotone_eapprox f hab) le_rfl
  have hLim := tendsto_atTop_iSup hGmono
  rw [← lintegral_eq_iSup_eapprox_lintegral hf] at hLim
  have hR := (ENNReal.tendsto_toReal (hFin ν)).comp hLim
  have hR' : Tendsto (fun n => (∫⁻ x,g n x ∂ν).toReal) atTop (𝓝 (∫⁻ x,f x ∂ν).toReal) := by
    simpa only [Function.comp_def,(g _).lintegral_eq_lintegral] using hR
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hR' (ε/3) (by linarith)).exists
  rw [Real.dist_eq] at hj
  have hBound (q : Measure K) [IsFiniteMeasure q] (hq : q≤ν) :
      |(∫⁻ x,f x ∂q).toReal-(∫⁻ x,g j x ∂q).toReal| < ε/3 := by
    have hres (r : Measure K) [IsFiniteMeasure r] :
        (∫⁻ x,(f x-g j x) ∂r).toReal =
          (∫⁻ x,f x ∂r).toReal-(∫⁻ x,g j x ∂r).toReal := by
      rw [lintegral_sub (g j).measurable (hFinG r j) (Eventually.of_forall (hG j)),
        ENNReal.toReal_sub_of_le (lintegral_mono (hG j)) (hFin r)]
    have hM : (∫⁻ x,(f x-g j x) ∂q).toReal≤(∫⁻ x,(f x-g j x) ∂ν).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top (hFin ν) (lintegral_mono (fun _ => tsub_le_self)))
        (lintegral_mono' hq le_rfl)
    rw [hres q,hres ν] at hM
    have hle := ENNReal.toReal_mono (hFin q) (lintegral_mono (hG j) :
      (∫⁻ x,g j x ∂q)≤∫⁻ x,f x ∂q)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [neg_abs_le ((∫⁻ x,g j x ∂ν).toReal-(∫⁻ x,f x ∂ν).toReal)]
  filter_upwards [Metric.tendsto_nhds.mp (hg j) (ε/3) (by linarith)] with n hn
  have h1 := hBound (a n) (ha n)
  have h2 := hBound b hb
  rw [← Real.dist_eq] at h1 h2
  have hd := dist_triangle4 ((∫⁻ x,f x ∂a n).toReal) ((∫⁻ x,g j x ∂a n).toReal)
    ((∫⁻ x,g j x ∂b).toReal) ((∫⁻ x,f x ∂b).toReal)
  rw [dist_comm ((∫⁻ x,g j x ∂b).toReal) ((∫⁻ x,f x ∂b).toReal)] at hd
  linarith

#print axioms dominated_measure_real_tendsto_of_ring
#print axioms dominated_setwise_lintegral_toReal_tendsto
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

variable {K : Type*} [mK : MeasurableSpace K]

def finiteGeneratingPrefix [MeasurableSpace.CountablyGenerated K] (n : ℕ)
    (x : K) : Fin n→Bool := fun j => by classical exact decide (x∈MeasurableSpace.natGeneratingSequence K j)

theorem finiteGeneratingPrefix_measurable [MeasurableSpace.CountablyGenerated K] (n : ℕ) :
    Measurable (finiteGeneratingPrefix (K := K) n) := by
  classical
  apply Measurable.of_eval
  intro i
  apply measurable_to_countable
  intro x
  let D := MeasurableSpace.natGeneratingSequence K i
  have hD := MeasurableSpace.measurableSet_natGeneratingSequence (α := K) i
  by_cases h : x∈D
  · have ee : (fun y => finiteGeneratingPrefix n y i) ⁻¹' {finiteGeneratingPrefix n x i}=D := by
      ext y
      change decide (y∈D)=decide (x∈D) ↔ y∈D
      simp [h]
    rwa [ee]
  · have ee : (fun y => finiteGeneratingPrefix n y i) ⁻¹' {finiteGeneratingPrefix n x i}=Dᶜ := by
      ext y
      change decide (y∈D)=decide (x∈D) ↔ y∈Dᶜ
      simp [h]
    rw [ee]
    exact hD.compl

@[instance_reducible] def finiteGeneratingField [MeasurableSpace.CountablyGenerated K] (n : ℕ) : MeasurableSpace K :=
  MeasurableSpace.comap (finiteGeneratingPrefix n) inferInstance

theorem finiteGeneratingField_monotone [MeasurableSpace.CountablyGenerated K] :
    Monotone (finiteGeneratingField (K := K)) := by
  intro a b hab
  let f (v : Fin b→Bool) (j : Fin a) := v (Fin.castLE hab j)
  have hf : Measurable f := measurable_of_countable _
  change MeasurableSpace.comap (finiteGeneratingPrefix a) _≤
    MeasurableSpace.comap (finiteGeneratingPrefix b) _
  rw [show finiteGeneratingPrefix (K := K) a=f∘finiteGeneratingPrefix b from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hf.comap_le

def finiteGeneratingRing [MeasurableSpace.CountablyGenerated K] : Set (Set K) :=
  {C | ∃ n, MeasurableSet[finiteGeneratingField n] C}

theorem finiteGeneratingRing_isRing [MeasurableSpace.CountablyGenerated K] :
    IsSetRing (finiteGeneratingRing (K := K)) := by
  refine ⟨⟨0,@MeasurableSet.empty K (finiteGeneratingField 0)⟩,?_ ,?_⟩
  · rintro C D ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨max c d,(finiteGeneratingField_monotone (le_max_left c d) C hc).union
      (finiteGeneratingField_monotone (le_max_right c d) D hd)⟩
  · rintro C D ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨max c d,(finiteGeneratingField_monotone (le_max_left c d) C hc).diff
      (finiteGeneratingField_monotone (le_max_right c d) D hd)⟩

theorem finiteGeneratingRing_generates [MeasurableSpace.CountablyGenerated K] :
    mK=MeasurableSpace.generateFrom (finiteGeneratingRing (K := K)) := by
  classical
  apply le_antisymm
  · apply (MeasurableSpace.generateFrom_natGeneratingSequence K).symm.le.trans
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨n,rfl⟩
    refine ⟨n+1,?_⟩
    let j : Fin (n+1) := ⟨n,Nat.lt_succ_self n⟩
    change MeasurableSet[MeasurableSpace.comap (finiteGeneratingPrefix (K := K) (n+1)) _] _
    apply MeasurableSpace.measurableSet_comap.mpr
    refine ⟨(fun v : Fin (n+1)→Bool => v j) ⁻¹' {true},
      (measurable_pi_apply j) (measurableSet_singleton true),?_⟩
    ext x
    change decide (x∈MeasurableSpace.natGeneratingSequence K n)=true ↔ _
    simp
  · apply MeasurableSpace.generateFrom_le
    rintro C ⟨n,hC⟩
    exact (finiteGeneratingPrefix_measurable (K := K) n).comap_le C hC

theorem levelPartition_mass_recovers_field_test {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (g : K→I) (hg : Measurable g)
    (a b : Measure K) (h : ∀ i, a (g ⁻¹' {i})=b (g ⁻¹' {i}))
    {C : Set K} (hC : MeasurableSet[MeasurableSpace.comap g inferInstance] C) : a C=b C := by
  obtain ⟨D,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hC
  have hEq : (⋃ i : D, g ⁻¹' ({i.1} : Set I))=g ⁻¹' D := by
    ext x
    simp only [mem_iUnion,mem_preimage,mem_singleton_iff,Subtype.exists]
    exact ⟨fun ⟨i,hi,e⟩ => e.symm ▸ hi,fun hi => ⟨g x,hi,rfl⟩⟩
  have hd : Pairwise (onFun Disjoint (fun i : D => g ⁻¹' ({i.1} : Set I))) := by
    intro i j h
    exact disjoint_left.mpr fun x hx hy => h (Subtype.ext (hx.symm.trans hy))
  rw [← hEq,measure_iUnion hd (fun i => hg (measurableSet_singleton _)),
    measure_iUnion hd (fun i => hg (measurableSet_singleton _))]
  exact tsum_congr (fun i => h i.1)

#print axioms finiteGeneratingRing_generates
#print axioms levelPartition_mass_recovers_field_test
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 720000

variable {K : Type*} [mK : MeasurableSpace K]

theorem finite_subdivide_exact {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (ν : Measure K) [IsFiniteMeasure ν] (hDiff : EventAtomlessOn ν (univ : Set K))
    (D : MeasureCellPartition (univ : Set K) J) (γ : I→Measure K)
    (hγ : Measure.sum γ=ν) :
    ∃ A : MeasureCellPartition (univ : Set K) I,
      ∀ i j, ν (A.cells i∩D.cells j)=γ i (D.cells j) := by
  classical
  have hsum (j : J) : (∑ i,γ i (D.cells j))=ν (D.cells j) := by
    rw [← hγ,Measure.sum_apply _ (D.measurable j),tsum_fintype]
  choose T hT using fun j => (hDiff.mono (subset_univ (D.cells j))).indexed_partition
    (D.measurable j) I (fun i => γ i (D.cells j)) (hsum j)
  let A (i : I) := ⋃ j,(T j).cells i
  refine ⟨⟨A,fun i => MeasurableSet.iUnion (fun j => (T j).measurable i),?_ ,?_⟩,?_⟩
  · intro i k hik
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hy
    by_cases h : j=l
    · subst l
      exact disjoint_left.mp ((T j).disjoint hik) hj hl
    · exact disjoint_left.mp (D.disjoint h) ((T j).sub _ hj) ((T l).sub _ hl)
  · rw [show (⋃ i,A i)=⋃ j,D.cells j by
      ext x
      simp only [A,mem_iUnion]
      constructor
      · rintro ⟨i,j,hj⟩
        exact ⟨j,(T j).sub i hj⟩
      · rintro ⟨j,hj⟩
        have hm : x∈⋃ i,(T j).cells i := (T j).cover.symm ▸ hj
        obtain ⟨i,hi⟩ := mem_iUnion.mp hm
        exact ⟨i,j,hi⟩,D.cover]
  · intro i j
    have he : A i∩D.cells j=(T j).cells i := by
      ext x
      constructor
      · rintro ⟨hx,hj⟩
        obtain ⟨k,hk⟩ := mem_iUnion.mp hx
        have e : k=j := by
          by_contra h
          exact disjoint_left.mp (D.disjoint h) ((T k).sub i hk) hj
        exact e ▸ hk
      · exact fun h => ⟨mem_iUnion.mpr ⟨j,h⟩,(T j).sub i h⟩
    change ν (A i∩D.cells j)=γ i (D.cells j)
    rw [he,hT]

theorem finitePrefix_measureBudget (ν : Measure K) [IsFiniteMeasure ν]
    (γ : ℕ→Measure K) (hγ : Measure.sum γ=ν) (n : ℕ) :
    ∃ β : Fin (n+1)→Measure K,
      Measure.sum β=ν ∧ (∀ k : Fin n, β k.succ=γ k) ∧
      β 0 univ=ν univ-(∑ k∈Finset.range n,γ k univ) := by
  classical
  let head : Measure K := ∑ k ∈ Finset.range n,γ k
  have hLe : head≤ν := by
    rw [← hγ]
    apply Measure.le_iff.mpr
    intro C hC
    rw [show head=∑ k ∈ Finset.range n,γ k from rfl,Measure.finsetSum_apply _ _ C,
      Measure.sum_apply _ hC]
    exact ENNReal.sum_le_tsum (Finset.range n)
  letI : IsFiniteMeasure head := isFiniteMeasure_of_le _ hLe
  let β : Fin (n+1)→Measure K := Fin.cases (ν-head) (fun j : Fin n => γ j)
  refine ⟨β,?_ ,fun _ => rfl,?_⟩
  · ext1 C hC
    rw [Measure.sum_apply _ hC,tsum_fintype,Fin.sum_univ_succ]
    change (ν-head) C+(∑ k : Fin n,γ k C)=ν C
    have hs := Measure.finsetSum_apply (Finset.range n) γ C
    have hF : (∑ k : Fin n,γ k C)=head C := by
      rw [show head=∑ k ∈ Finset.range n,γ k from rfl,hs]
      exact Fin.sum_univ_eq_sum_range (fun k => γ k C) n
    rw [hF,← Measure.add_apply,Measure.sub_add_cancel_of_le hLe]
  · change (ν-head) univ=ν univ-(∑ k∈Finset.range n,γ k univ)
    rw [Measure.sub_apply MeasurableSet.univ hLe,show head=∑ k ∈ Finset.range n,γ k from rfl,
      Measure.finsetSum_apply _ _ univ]

structure SequentialMassChoices (ν : Measure K) (γ : ℕ→Measure K) where
  stage : ℕ→MeasureCellPartition (univ : Set K) ℕ
  realMass_bound : ∀ n q, ν ((stage n).cells (q+1))≤γ q univ
  dummy_vanishes : Tendsto (fun n => ν.real ((stage n).cells 0)) atTop (𝓝 0)
  coordinate_limit : ∀ q C, MeasurableSet C →
    Tendsto (fun n => (ν.restrict ((stage n).cells (q+1))).real C) atTop (𝓝 ((γ q).real C))

theorem atomless_countablyGenerated_sequence_choices [MeasurableSpace.CountablyGenerated K]
    (ν : Measure K) [IsFiniteMeasure ν] (hDiff : EventAtomlessOn ν (univ : Set K))
    (γ : ℕ→Measure K) (hγ : Measure.sum γ=ν) :
    Nonempty (SequentialMassChoices ν γ) := by
  classical
  choose β hβ hBq hB0 using fun n => finitePrefix_measureBudget ν γ hγ n
  let G (n : ℕ) := finiteGeneratingPrefix (K := K) n
  let D (n : ℕ) : MeasureCellPartition (univ : Set K) (Fin n→Bool) :=
    ⟨fun j => G n ⁻¹' {j},fun j => finiteGeneratingPrefix_measurable n (measurableSet_singleton _),
      fun a b hab => disjoint_left.mpr fun x hx hy => hab (hx.symm.trans hy),
      eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨G n x,rfl⟩)⟩
  choose A hA using fun n => finite_subdivide_exact ν hDiff (D n) (β n) (hβ n)
  let C (n j : ℕ) := if h : j<n+1 then (A n).cells ⟨j,h⟩ else ∅
  have hCn (n : ℕ) (j : Fin (n+1)) : C n j=(A n).cells j :=
    dite_eq_left j.isLt
  have hClow (n j : ℕ) (h : ¬j<n+1) : C n j=∅ := dite_eq_right h
  let T (n : ℕ) : MeasureCellPartition (univ : Set K) ℕ := {
    cells := C n
    measurable := fun j => by
      by_cases hj : j<n+1
      · rw [show C n j=(A n).cells ⟨j,hj⟩ from hCn n ⟨j,hj⟩]
        exact (A n).measurable _
      · rw [hClow n j hj]
        exact MeasurableSet.empty
    disjoint := by
      intro a b hab
      change Disjoint (C n a) (C n b)
      by_cases ha : a<n+1
      · by_cases hb : b<n+1
        · rw [show C n a=(A n).cells ⟨a,ha⟩ from hCn n ⟨a,ha⟩,
            show C n b=(A n).cells ⟨b,hb⟩ from hCn n ⟨b,hb⟩]
          exact (A n).disjoint (fun h => hab (congrArg Fin.val h))
        · rw [hClow n b hb]
          simp
      · rw [hClow n a ha]
        simp
    cover := by
      apply eq_univ_of_forall
      intro x
      have hx : x∈⋃ j,(A n).cells j := (A n).cover.symm ▸ mem_univ _
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j,(hCn n j).symm ▸ hj⟩ }
  have hExact (n : ℕ) (j : Fin (n+1)) {E : Set K}
      (hE : MeasurableSet[finiteGeneratingField n] E) :
      (ν.restrict (C n j)) E=β n j E := by
    apply levelPartition_mass_recovers_field_test (G n) (finiteGeneratingPrefix_measurable n) _ _ _ hE
    intro i
    rw [Measure.restrict_apply (finiteGeneratingPrefix_measurable n (measurableSet_singleton i)),
      hCn,inter_comm]
    exact hA n j i
  have hUniv (n : ℕ) (j : Fin (n+1)) : ν (C n j)=β n j univ := by
    have h := hExact n j (@MeasurableSet.univ K (finiteGeneratingField n))
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
    exact h
  have hBound (n q : ℕ) : ν (C n (q+1))≤γ q univ := by
    by_cases h : q<n
    · let j : Fin n := ⟨q,h⟩
      have k := hUniv n j.succ
      rw [hBq] at k
      exact k.le
    · rw [hClow n _ (by omega),measure_empty]
      exact bot_le
  have hγdom (q : ℕ) : γ q≤ν := (Measure.le_sum γ q).trans_eq hγ
  have ht (q : ℕ) (n : ℕ) : ν.restrict (C n (q+1))≤ν := Measure.restrict_le_self
  refine ⟨⟨T,hBound,?_ ,?_⟩⟩
  · have hu : (∑' k,γ k univ)=ν univ := by
      rw [← Measure.sum_apply _ MeasurableSet.univ,hγ]
    have hS := ENNReal.tendsto_nat_tsum (fun k => γ k univ)
    rw [hu] at hS
    have hT := (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp hS
    have hw (n : ℕ) : (ν (C n 0)).toReal=
        (ν univ).toReal-(∑ k∈Finset.range n,γ k univ).toReal := by
      change (ν (C n ((0:Fin (n+1)):ℕ))).toReal=_
      rw [hUniv n (0 : Fin (n+1)),hB0,ENNReal.toReal_sub_of_le _ (measure_ne_top _ _)]
      rw [← hu]
      exact ENNReal.sum_le_tsum (Finset.range n)
    have hL := (tendsto_const_nhds (x := (ν univ).toReal)).sub hT
    change Tendsto (fun n => (ν (C n 0)).toReal) atTop (𝓝 0)
    simp_rw [hw]
    simpa only [Function.comp_def,sub_self] using hL
  · intro q E hE
    apply dominated_measure_real_tendsto_of_ring ν finiteGeneratingRing_isRing
      ⟨0,@MeasurableSet.univ K (finiteGeneratingField 0)⟩ finiteGeneratingRing_generates _ _ (ht q) (hγdom q) _ hE
    rintro D' ⟨m,hm⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max m (q+1))] with n hn
    have hq : q<n := by omega
    have hmn : m≤n := (le_max_left _ _).trans hn
    let j : Fin n := ⟨q,hq⟩
    have h := hExact n j.succ (finiteGeneratingField_monotone hmn _ hm)
    rw [hBq] at h
    exact congrArg ENNReal.toReal h.symm

#print axioms finite_subdivide_exact
#print axioms finitePrefix_measureBudget
#print axioms atomless_countablyGenerated_sequence_choices
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 720000

abbrev WeightReadoutSpace := (ℕ→ℕ) × (ℕ→ℝ≥0∞)

variable {X : Type*} [MeasurableSpace X]

/-- An auxiliary countably generated atomless readout, even when the
original measurable space has no standard-Borel presentation. -/
theorem atomless_weight_readout (μ : Measure X) [IsFiniteMeasure μ]
    (hDiff : EventAtomlessOn μ (univ : Set X)) (f : ℕ→X→ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∃ r : X→WeightReadoutSpace, Measurable r ∧
      (∀ x i, (r x).2 i=f i x) ∧ EventAtomlessOn (μ.map r) univ := by
  classical
  choose C hC using fun n => hDiff.equal_partition MeasurableSet.univ (Fin (n+1))
  choose d hd using fun n => whole_base_partition_label (C n)
  have hdm (n : ℕ) : Measurable (d n) :=
    measurable_to_countable (fun x => hd n (d n x) ▸ (C n).measurable (d n x))
  let r (x : X) : WeightReadoutSpace := (fun n => ((d n x):ℕ),fun i => f i x)
  have hr : Measurable r := (Measurable.of_eval (fun n =>
    (measurable_of_countable (Fin.val : Fin (n+1)→ℕ)).comp (hdm n))).prodMk (Measurable.of_eval hf)
  let ν := μ.map r
  letI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ.map r))
  refine ⟨r,hr,fun _ _ => rfl,?_⟩
  intro E _ hE hp
  have hdiv : μ univ / ν E < ∞ := ENNReal.div_lt_top (measure_ne_top μ univ) hp.ne'
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hdiv.ne
  have hn' : μ univ / ν E < (n+1:ℕ) := hn.trans_le (by exact_mod_cast Nat.le_succ n)
  have hm : μ univ < ((n+1:ℕ):ℝ≥0∞)*ν E :=
    (ENNReal.div_lt_iff (Or.inl hp.ne') (Or.inl (measure_ne_top _ _))).mp hn'
  have ht : μ univ / ((n+1:ℕ):ℝ≥0∞)<ν E :=
    (ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp))).mpr (by simpa only [mul_comm] using hm)
  let D (k : ℕ) := {z : WeightReadoutSpace | z.1 n=k}
  have hDm (k : ℕ) : MeasurableSet (D k) :=
    ((measurable_pi_apply n).comp measurable_fst) (measurableSet_singleton _)
  have hCap (k : ℕ) : ν (D k)<ν E := by
    change μ.map r (D k)<ν E
    rw [Measure.map_apply hr (hDm k)]
    by_cases hk : k<n+1
    · let a : Fin (n+1) := ⟨k,hk⟩
      have hEq : r ⁻¹' D k=(C n).cells a := by
        rw [← hd n a]
        ext x
        change (d n x).val=k ↔ d n x=a
        exact ⟨fun h => Fin.ext (show (d n x).val=a.val from h),fun h => congrArg Fin.val h⟩
      rw [hEq,hC]
      simpa using ht
    · have hEq : r ⁻¹' D k=∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        hk ((show (d n x).val=k from hx) ▸ (d n x).isLt)
      rw [hEq,measure_empty]
      exact hp
  have hAll : (⋃ k,E∩D k)=E := by
    ext z
    simp only [mem_iUnion,mem_inter_iff]
    exact ⟨fun ⟨k,h,_⟩ => h,fun h => ⟨z.1 n,h,rfl⟩⟩
  have hex : ∃ k, 0<ν (E∩D k) := by
    by_contra! hn
    have hh : ν (⋃ k,E∩D k)=0 := measure_iUnion_null (fun k => nonpos_iff_eq_zero.mp (hn k))
    exact hp.ne' (hAll ▸ hh)
  obtain ⟨k,hk⟩ := hex
  refine ⟨E∩D k,inter_subset_left,hE.inter (hDm k),hk,?_⟩
  rw [measure_sdiff inter_subset_left (hE.inter (hDm k)).nullMeasurableSet (measure_ne_top _ _)]
  exact tsub_pos_of_lt ((measure_mono inter_subset_right).trans_lt (hCap k))

theorem WeightReadoutSpace.countablyGenerated : MeasurableSpace.CountablyGenerated WeightReadoutSpace :=
  inferInstance

#print axioms atomless_weight_readout
#print axioms WeightReadoutSpace.countablyGenerated
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 850000

variable {K : Type*} [MeasurableSpace K]

theorem SequentialMassChoices.weighted_coordinate_limit {ν : Measure K} [IsFiniteMeasure ν]
    {γ : ℕ→Measure K} (A : SequentialMassChoices ν γ) (i : ℕ) (b : K→ℝ≥0∞)
    (hb : Measurable b) (hDom : γ i≤ν) (hγ : γ i=ν.withDensity b) {θ : Measure K} (hθ : θ≤ν) :
    Tendsto (fun n => θ.real ((A.stage n).cells (i+1))) atTop (𝓝 (∫⁻ x,b x ∂θ).toReal) := by
  letI : IsFiniteMeasure θ := isFiniteMeasure_of_le _ hθ
  let f (x : K) := min (θ.rnDeriv ν x) 1
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).min measurable_const
  have hF : ν.withDensity f=θ := by
    rw [withDensity_congr_ae (show f=ᵐ[ν] θ.rnDeriv ν from
      (Measure.rnDeriv_le_one_of_le hθ).mono fun x h => min_eq_left h)]
    exact Measure.withDensity_rnDeriv_eq _ _ hθ.absolutelyContinuous
  have hD := dominated_setwise_lintegral_toReal_tendsto ν
    (fun n => ν.restrict ((A.stage n).cells (i+1))) (γ i)
    (fun _ => Measure.restrict_le_self) hDom
    (A.coordinate_limit i) f hf (fun _ => min_le_right _ _)
  have hh (n : ℕ) : (∫⁻ x,f x ∂ν.restrict ((A.stage n).cells (i+1))).toReal=
      θ.real ((A.stage n).cells (i+1)) := by
    rw [Measure.real,← hF,withDensity_apply _ ((A.stage n).measurable _)]
  have he : (∫⁻ x,f x ∂γ i)=(∫⁻ x,b x ∂θ) := by
    rw [hγ,← hF,lintegral_withDensity_eq_lintegral_mul ν hb hf,
      lintegral_withDensity_eq_lintegral_mul ν hf hb,mul_comm]
  simpa only [hh,he] using hD

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem atomless_traceBand_actual_sequence
    (hDiff : EventAtomlessOn μ (univ : Set X)) (e₀ : TraceLiftIndex P p)
    (i : Y) (hi : CountablyGeneratedAC (traceLift P p) (P i)) :
    ∃ e : ℕ→TraceLiftIndex P p,
      Tendsto (fun n => originalSetwiseRead (P (e n).1)) atTop (𝓝 (originalSetwiseRead (P i))) := by
  classical
  obtain ⟨F⟩ := traceFragmentDensityChart_exists hp hP i e₀
  obtain ⟨r,hr,hrF,hDiffR⟩ := atomless_weight_readout μ hDiff F.mass F.measurable_mass
  let ν := μ.map r
  letI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ.map r))
  let zeta (z : WeightReadoutSpace) := ∑' j,z.2 j
  have hz : Measurable zeta := Measurable.tsum (fun j => (measurable_pi_apply j).comp measurable_snd)
  let good := {z | zeta z=1}
  have hGood : MeasurableSet good := measurableSet_eq_fun hz measurable_const
  let b (j : ℕ) (z : WeightReadoutSpace) := if z∈good then z.2 j else if j=0 then 1 else 0
  have hb (j : ℕ) : Measurable (b j) :=
    ((measurable_pi_apply j).comp measurable_snd).ite hGood measurable_const
  have hB (z : WeightReadoutSpace) : (∑' j,b j z)=1 := by
    by_cases h : z∈good
    · simp only [b,ite_eq_left h]
      exact h
    · simp [b,h,tsum_ite_eq]
  have hB1 (j : ℕ) (z : WeightReadoutSpace) : b j z≤1 := (ENNReal.le_tsum j).trans_eq (hB z)
  let γ (j : ℕ) := ν.withDensity (b j)
  have hγ : Measure.sum γ=ν := by
    rw [show Measure.sum γ=Measure.sum (fun j => ν.withDensity (b j)) from rfl,← withDensity_tsum hb]
    have hEq : (∑' j,b j)=(1 : WeightReadoutSpace→ℝ≥0∞) := by
      funext z
      rw [Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable),hB]
      rfl
    rw [hEq,withDensity_one]
  obtain ⟨A⟩ := atomless_countablyGenerated_sequence_choices ν hDiffR γ hγ
  let D (n : ℕ) : MeasureCellPartition (univ : Set X) ℕ :=
    ⟨fun j => r ⁻¹' (A.stage n).cells j,fun j => hr ((A.stage n).measurable j),
      fun a b hab => ((A.stage n).disjoint hab).preimage r,
      by rw [← preimage_iUnion,(A.stage n).cover,preimage_univ]⟩
  let R : ℕ→TraceLiftIndex P p
    | 0 => e₀
    | q+1 => F.fragments.source q
  choose e he using fun n => tracePasting_partition_cuts hp hP hFull (D n) R e₀
  have hWeightSum : ∀ᵐ x ∂μ, (∑' q,F.mass q x)=1 := by
    have hR := traceResidual_mass_is_integral hp hP i F
    rw [finiteBandRest_eq_zero_of_mem _ _ hi,Measure.coe_zero,Pi.zero_apply] at hR
    have hT : Measurable (fun x => (1:ℝ≥0∞)-(∑' q,F.mass q x)) :=
      measurable_const.sub (Measurable.tsum F.measurable_mass)
    have hz := (lintegral_eq_zero_iff hT).mp hR.symm
    exact hz.mono (fun x hx => le_antisymm (F.sum_le_one x) (tsub_eq_zero_iff_le.mp hx))
  have hBbase (q : ℕ) : (b q∘r)=ᵐ[μ] F.mass q := by
    filter_upwards [hWeightSum] with x hx
    have hMem : r x∈good := by
      change (∑' j,(r x).2 j)=1
      simpa only [hrF] using hx
    change b q (r x)=F.mass q x
    rw [show b q (r x)=(r x).2 q from ite_eq_left hMem,hrF]
  have hProject : Measure.sum (fun q => (P i).restrict (F.fragments.carrier q)) = P i := by
    rw [F.fragments.exact_projection]
    exact le_antisymm (finiteBandPart_le _ _) (finiteBandPart_greatest _ hi le_rfl)
  have hMassEqual (n : ℕ) : P (e n).1 univ=P i univ := by
    have hh := congrArg (fun a : Measure X => a univ) ((hP (e n).1).trans (hP i).symm)
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using hh
  have hPart (C : Set S) (hC : MeasurableSet C) (q : ℕ) :
      Tendsto (fun n => ((P (e n).1).restrict (p ⁻¹' (D n).cells (q+1))).real C)
        atTop (𝓝 (((P i).restrict (F.fragments.carrier q)).real C)) := by
    let v := P (F.fragments.source q).1
    let f := r∘p
    have hf : Measurable f := hr.comp hp
    let θ := (v.restrict C).map f
    have hθ : θ≤ν := by
      have hν : v.map f=ν := by
        change v.map (r∘p)=μ.map r
        rw [← Measure.map_map hr hp,show v.map p=μ from hP _]
      exact (Measure.map_mono Measure.restrict_le_self hf).trans_eq hν
    have ht := A.weighted_coordinate_limit q (b q) (hb q) ((Measure.le_sum γ q).trans_eq hγ) rfl hθ
    have he' (n : ℕ) :
        ((P (e n).1).restrict (p ⁻¹' (D n).cells (q+1))).real C=θ.real ((A.stage n).cells (q+1)) := by
      rw [he,Measure.real,Measure.real]
      change ((v.restrict (f ⁻¹' (A.stage n).cells (q+1))) C).toReal=_
      rw [Measure.restrict_apply hC,show θ=(v.restrict C).map f from rfl,
        Measure.map_apply hf ((A.stage n).measurable _),Measure.restrict_apply (hf ((A.stage n).measurable _)),
        inter_comm]
    have hEq : (∫⁻ x,b q x ∂θ).toReal=(((P i).restrict (F.fragments.carrier q)).real C) := by
      have hAE : (b q∘r∘p)=ᵐ[v] F.mass q∘p := by
        have h := hBbase q
        rw [← show v.map p=μ from hP _] at h
        exact ae_of_ae_map hp.aemeasurable h
      have hd : v.withDensity (b q∘f)=(P i).restrict (F.fragments.carrier q) :=
        (withDensity_congr_ae hAE).trans (F.actual_mass q)
      rw [show θ=(v.restrict C).map f from rfl,lintegral_map (hb q) hf]
      have hm := withDensity_apply (μ := v) (b q∘f) hC
      change (v.withDensity (b q∘f)) C = (∫⁻ x in C,b q (f x) ∂v) at hm
      rw [← hm,hd]
      rfl
    simpa only [he',hEq] using ht
  have hLower (C : Set S) (hC : MeasurableSet C) (s : ℝ) (hs : s<(P i).real C) :
      ∀ᶠ n : ℕ in atTop, s<(P (e n).1).real C := by
    let α (q : ℕ) := ((P i).restrict (F.fragments.carrier q)) C
    have hu : (∑' q,α q)=P i C := by
      rw [← Measure.sum_apply _ hC]
      exact congrArg (fun v : Measure S => v C) hProject
    have hPsum := ENNReal.tendsto_nat_tsum α
    rw [hu] at hPsum
    have hPR := (ENNReal.tendsto_toReal (measure_ne_top (P i) C)).comp hPsum
    obtain ⟨m,hm⟩ := (hPR.eventually (lt_mem_nhds hs)).exists
    have hS : Tendsto (fun n => ∑ q ∈ Finset.range m,
        ((P (e n).1).restrict (p ⁻¹' (D n).cells (q+1))).real C)
        atTop (𝓝 (∑ q ∈ Finset.range m, (α q).toReal)) :=
      tendsto_finsetSum _ (fun q _ => hPart C hC q)
    rw [← ENNReal.toReal_sum (fun q _ => measure_ne_top ((P i).restrict (F.fragments.carrier q)) C)] at hS
    filter_upwards [hS.eventually (lt_mem_nhds hm)] with n hn
    have hAll : Measure.sum (fun q => (P (e n).1).restrict (p ⁻¹' (D n).cells q))=P (e n).1 := by
      rw [← Measure.restrict_iUnion (fun a b hab => ((D n).disjoint hab).preimage p)
        (fun q => hp ((D n).measurable q)),← preimage_iUnion,(D n).cover,preimage_univ,Measure.restrict_univ]
    have hLe : (∑ q ∈ Finset.range m,((P (e n).1).restrict (p ⁻¹' (D n).cells (q+1))) C)≤P (e n).1 C := by
      let f := fun q : ℕ => ((P (e n).1).restrict (p ⁻¹' (D n).cells q)) C
      have hsum : (∑ q ∈ Finset.range m,f (q+1))=
          ∑ q ∈ (Finset.range m).image Nat.succ,f q := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
      calc
        _ ≤ ∑' q,f q := hsum.trans_le (ENNReal.sum_le_tsum _)
        _ = P (e n).1 C := by rw [← Measure.sum_apply _ hC,hAll]
    have hLeR := ENNReal.toReal_mono (measure_ne_top (P (e n).1) C) hLe
    rw [ENNReal.toReal_sum (fun q _ => measure_ne_top ((P (e n).1).restrict (p ⁻¹' (D n).cells (q+1))) C)] at hLeR
    exact hn.trans_le hLeR
  refine ⟨e,tendsto_pi_nhds.2 (fun C => ?_)⟩
  apply tendsto_order.2
  refine ⟨fun s hs => hLower C.1 C.2 s hs,?_⟩
  intro s hs
  have hSplit (v : Measure S) [IsFiniteMeasure v] :
      v.real C.1 + v.real C.1ᶜ=v.real univ := by
    have h := congrArg ENNReal.toReal (measure_union (μ := v) disjoint_compl_right C.2.compl)
    rw [union_compl_self,ENNReal.toReal_add (measure_ne_top v C.1) (measure_ne_top v C.1ᶜ)] at h
    exact h.symm
  have hlt : (P i).real univ-s<(P i).real C.1ᶜ := by
    change (P i).real C.1<s at hs
    linarith [hSplit (P i)]
  filter_upwards [hLower C.1ᶜ C.2.compl _ hlt] with n hn
  have hh := hSplit (P (e n).1)
  have hEq : (P (e n).1).real univ=(P i).real univ := congrArg ENNReal.toReal (hMassEqual n)
  change (P (e n).1).real C.1<s
  linarith

#print axioms SequentialMassChoices.weighted_coordinate_limit
#print axioms atomless_traceBand_actual_sequence
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology symmDiff
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 850000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem originalSetwiseTrace_sequence_iff (B : ActualBaseAtoms μ)
    (e₀ : TraceLiftIndex P p) (i : Y) :
    originalSetwiseRead (P i)∈seqClosure (originalSetwiseTrace P p) ↔
      CountablyGeneratedAC (traceLift P p) (P i) ∧ AtomicDeterministic B p (P i) := by
  refine ⟨originalSetwiseTrace_sequence_necessary hp hP hFull B e₀ i,?_⟩
  rintro ⟨hi,ha⟩
  let A := B.region
  have hA : MeasurableSet A := B.region_measurable
  let R := baseCutLifts P p A
  let Q := baseCutLifts P p Aᶜ
  let ν := μ.restrict Aᶜ
  have hQ : ∀ j, (Q j).map p=ν := baseCutLifts_map hp hP hA.compl
  have hQF : GeneratedCompleteLiftFamily Q p ν := baseCutLifts_complete hp hP hFull hA.compl e₀.1
  let e₁ : TraceLiftIndex Q p := ⟨e₀.1,EventTrace.measure_restrict e₀.2 _⟩
  have hQi := ((traceBandLaw_iff_two_baseCuts hp hP hFull hA e₀ i).mp hi).2
  have hDiff : EventAtomlessOn ν univ :=
    EventAtomlessOn.restrict_is_atomless hA.compl B.residual_diffuse
  obtain ⟨v,hv⟩ := atomless_traceBand_actual_sequence hp hQ hQF hDiff e₁ i hQi
  choose k hk hk' using fun n => baseCutLifts_paste hp hP hFull hA i (v n).1
  have hAt : EventTrace p (R i) := atomicDeterministic_restriction_trace hp hP B i ha
  have hTrace (n : ℕ) : EventTrace p (P (k n)) := by
    apply eventTrace_glue_complementary_base_cuts hp _ hA
    · change EventTrace p (R (k n))
      rw [show R (k n)=R i from hk n]
      exact hAt
    · change EventTrace p (Q (k n))
      rw [show Q (k n)=Q (v n).1 from hk' n]
      exact (v n).2
  refine ⟨fun n => originalSetwiseRead (P (k n)),fun n => ⟨⟨k n,hTrace n⟩,rfl⟩,?_⟩
  have he (j : Y) (C : OriginalMeasureEvent S) :
      originalSetwiseRead (P j) C=originalSetwiseRead (R j) C+originalSetwiseRead (Q j) C := by
    have h : R j+Q j=P j := by
      rw [show R j=(P j).restrict (p ⁻¹' A) from rfl,
        show Q j=(P j).restrict (p ⁻¹' Aᶜ) from rfl,preimage_compl,Measure.restrict_add_restrict_compl (hp hA)]
    have hEq := congrArg (fun w : Measure S => (w C.1).toReal) h
    change ((R j+Q j) C.1).toReal=(P j C.1).toReal at hEq
    rw [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hEq
    exact hEq.symm
  apply tendsto_pi_nhds.2
  intro C
  have hV := tendsto_pi_nhds.mp hv C
  have hJ (n : ℕ) : originalSetwiseRead (P (k n)) C=
      originalSetwiseRead (R i) C+originalSetwiseRead (Q (v n).1) C := by
    rw [he,show R (k n)=R i from hk n,show Q (k n)=Q (v n).1 from hk' n]
  simp_rw [hJ,he i C]
  exact tendsto_const_nhds.add hV

include hp hP hFull in
theorem nearest_single_trace_sequenceClosure (B : ActualBaseAtoms μ)
    (e₀ : TraceLiftIndex P p) (i : Y) (F : TraceFragmentDensityChart P p (P i))
    (H : LargestFiniteWeightHead F.mass 1) :
    ∃ k, originalSetwiseRead (P k)∈seqClosure (originalSetwiseTrace P p) ∧
      overlapDistance (P i) (P k)=
        (∫⁻ x in B.regionᶜ, (1-∑' q,F.mass q x) ∂μ).toReal+
        (∫⁻ x in B.region, (1-H.mass 0 x) ∂μ).toReal ∧
      ∀ j, originalSetwiseRead (P j)∈seqClosure (originalSetwiseTrace P p) →
        overlapDistance (P i) (P k)≤overlapDistance (P i) (P j) := by
  obtain ⟨k,hk,ha,hd,hm⟩ := nearest_original_atomic_traceBand_class hp hP hFull B e₀ i F H
  refine ⟨k,(originalSetwiseTrace_sequence_iff hp hP hFull B e₀ k).mpr ⟨hk,ha⟩,hd,?_⟩
  intro j hj
  obtain ⟨hj,haj⟩ := (originalSetwiseTrace_sequence_iff hp hP hFull B e₀ j).mp hj
  exact hm j hj haj

include hp hP hFull in
theorem nearest_conv_trace_sequenceClosure (e₀ : TraceLiftIndex P p) (i : Y)
    (F : TraceFragmentDensityChart P p (P i)) :
    ∃ k, originalSetwiseRead (P k)∈seqClosure (originalSetwiseConvTrace P p) ∧
      overlapDistance (P i) (P k)=(∫⁻ x, (1-∑' q,F.mass q x) ∂μ).toReal ∧
      ∀ j, originalSetwiseRead (P j)∈seqClosure (originalSetwiseConvTrace P p) →
        overlapDistance (P i) (P k)≤overlapDistance (P i) (P j) := by
  obtain ⟨k,hk,hd,hm⟩ := nearest_traceBandLift hp hP hFull i e₀
  have hR := traceResidual_mass_is_integral hp hP i F
  refine ⟨k,(originalSetwiseConvTrace_sequence_iff hp hP hFull e₀ k).mpr hk,?_ ,?_⟩
  · rw [hd]
    exact congrArg ENNReal.toReal hR
  · intro j hj
    exact hm j ((originalSetwiseConvTrace_sequence_iff hp hP hFull e₀ j).mp hj)

#print axioms originalSetwiseTrace_sequence_iff
#print axioms nearest_single_trace_sequenceClosure
#print axioms nearest_conv_trace_sequenceClosure
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 850000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem nearest_conv_trace_setwiseClosure (e₀ : TraceLiftIndex P p) (i : Y) :
    ∃ N, TraceNullEvent P p N ∧
      (∀ C, TraceNullEvent P p C → P i C≤P i N) ∧
      IsGreatest {v : ℝ | ∃ C A, MeasurableSet C ∧
        ConditionalAvailability (traceLift P p) p μ C A ∧
        v=(P i).real C-μ.real A} ((P i).real N) ∧
      ∃ k, originalSetwiseRead (P k)∈closure (originalSetwiseConvTrace P p) ∧
        overlapDistance (P i) (P k)=(P i).real N ∧
        ∀ j, originalSetwiseRead (P j)∈closure (originalSetwiseConvTrace P p) →
          overlapDistance (P i) (P k)≤overlapDistance (P i) (P j) := by
  obtain ⟨N,hN,k,hk,hd,hmin,hGreat⟩ := nearest_traceNullLaw_with_deficit hp hP hFull e₀ i
  refine ⟨N,hN,?_ ,hGreat,k,(originalSetwiseConvTrace_net_iff hp hP hFull e₀ k).mpr hk,hd,?_⟩
  · intro C hC
    have he : (P i).real C∈{v : ℝ | ∃ C A, MeasurableSet C ∧
        ConditionalAvailability (traceLift P p) p μ C A ∧
        v=(P i).real C-μ.real A} :=
      ⟨C,∅,hC.1,traceNullEvent_emptyAvailability hC,by simp⟩
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (hGreat.2 he)
  · intro j hj
    exact hmin j ((originalSetwiseConvTrace_net_iff hp hP hFull e₀ j).mp hj)

include hp hP hFull in
theorem nearest_single_trace_setwiseClosure_full_deficit (B : ActualBaseAtoms μ)
    (e₀ : TraceLiftIndex P p) (i : Y) (F : TraceFragmentDensityChart P p (P i))
    (H : LargestFiniteWeightHead F.mass 1) :
    ∃ N, TraceNullEvent (baseCutLifts P p B.regionᶜ) p N ∧
      (∀ C, TraceNullEvent (baseCutLifts P p B.regionᶜ) p C →
         baseCutLifts P p B.regionᶜ i C≤baseCutLifts P p B.regionᶜ i N) ∧
      IsGreatest {v : ℝ | ∃ C A, MeasurableSet C ∧
        ConditionalAvailability (traceLift (baseCutLifts P p B.regionᶜ) p) p (μ.restrict B.regionᶜ) C A ∧
        v=(baseCutLifts P p B.regionᶜ i).real C-(μ.restrict B.regionᶜ).real A}
        ((baseCutLifts P p B.regionᶜ i).real N) ∧
      ∃ k, originalSetwiseRead (P k)∈closure (originalSetwiseTrace P p) ∧
        overlapDistance (P i) (P k)=
          (baseCutLifts P p B.regionᶜ i).real N+(∫⁻ x in B.region,(1-H.mass 0 x) ∂μ).toReal ∧
        ∀ j, originalSetwiseRead (P j)∈closure (originalSetwiseTrace P p) →
          overlapDistance (P i) (P k)≤overlapDistance (P i) (P j) := by
  let Q := baseCutLifts P p B.regionᶜ
  let ν := μ.restrict B.regionᶜ
  have hQ : ∀ j, (Q j).map p=ν := baseCutLifts_map hp hP B.region_measurable.compl
  have hQF : GeneratedCompleteLiftFamily Q p ν :=
    baseCutLifts_complete hp hP hFull B.region_measurable.compl e₀.1
  let e₁ : TraceLiftIndex Q p := ⟨e₀.1,EventTrace.measure_restrict e₀.2 _⟩
  obtain ⟨N,hN,hMax,k,hk,hd,hm⟩ := nearest_single_trace_setwiseClosure hp hP hFull B e₀ i F H
  obtain ⟨M,hM,hMaxM,hG,_⟩ := nearest_conv_trace_setwiseClosure hp hQ hQF e₁ i
  have he : Q i N=Q i M := le_antisymm (hMaxM N hN) (hMax M hM)
  refine ⟨N,hN,hMax,?_ ,k,hk,hd,hm⟩
  change IsGreatest {v : ℝ | ∃ C A, MeasurableSet C ∧
    ConditionalAvailability (traceLift Q p) p ν C A ∧ v=(Q i).real C-ν.real A}
    ((Q i).real N)
  have hReal : (Q i).real N=(Q i).real M := congrArg ENNReal.toReal he
  rw [hReal]
  exact hG

/-- All four original-event closure classes and all attained distance
formulae, with one actual representative of the base atomic region. -/
structure PrintedSequencesAndNets (P : Y→Measure S) [∀ i, IsFiniteMeasure (P i)]
    (p : S→X) (μ : Measure X) (B : ActualBaseAtoms μ) : Prop where
  pure_availability : ∀ C : Set S, MeasurableSet C →
    ∃ A, ConditionalAvailability (traceLift P p) p μ C A ∧
      ∃ e : TraceLiftIndex P p, ((P e.1).restrict C).map p=μ.restrict A
  convex_net : ∀ i, originalSetwiseRead (P i)∈closure (originalSetwiseConvTrace P p) ↔
    TraceNullLaw P p (P i)
  extreme_net : ∀ i, originalSetwiseRead (P i)∈closure (originalSetwiseTrace P p) ↔
    TraceNullLaw P p (P i) ∧ AtomicDeterministic B p (P i)
  convex_sequence : ∀ i, originalSetwiseRead (P i)∈seqClosure (originalSetwiseConvTrace P p) ↔
    CountablyGeneratedAC (traceLift P p) (P i)
  extreme_sequence : ∀ i, originalSetwiseRead (P i)∈seqClosure (originalSetwiseTrace P p) ↔
    CountablyGeneratedAC (traceLift P p) (P i) ∧ AtomicDeterministic B p (P i)
  charts : ∀ i, Nonempty (Σ F : TraceFragmentDensityChart P p (P i), LargestFiniteWeightHead F.mass 1)
  convex_net_distance : ∀ i, ∃ N, TraceNullEvent P p N ∧
    (∀ C, TraceNullEvent P p C → P i C≤P i N) ∧
    IsGreatest {v : ℝ | ∃ C A, MeasurableSet C ∧
      ConditionalAvailability (traceLift P p) p μ C A ∧
      v=(P i).real C-μ.real A} ((P i).real N) ∧
    ∃ k, originalSetwiseRead (P k)∈closure (originalSetwiseConvTrace P p) ∧
      overlapDistance (P i) (P k)=(P i).real N ∧
      ∀ j, originalSetwiseRead (P j)∈closure (originalSetwiseConvTrace P p) →
        overlapDistance (P i) (P k)≤overlapDistance (P i) (P j)
  extreme_net_distance : ∀ i (F : TraceFragmentDensityChart P p (P i))
    (H : LargestFiniteWeightHead F.mass 1),
    ∃ N, TraceNullEvent (baseCutLifts P p B.regionᶜ) p N ∧
      (∀ C, TraceNullEvent (baseCutLifts P p B.regionᶜ) p C →
        baseCutLifts P p B.regionᶜ i C≤baseCutLifts P p B.regionᶜ i N) ∧
      IsGreatest {v : ℝ | ∃ C A, MeasurableSet C ∧
      ConditionalAvailability (traceLift (baseCutLifts P p B.regionᶜ) p) p (μ.restrict B.regionᶜ) C A ∧
      v=(baseCutLifts P p B.regionᶜ i).real C-(μ.restrict B.regionᶜ).real A}
      ((baseCutLifts P p B.regionᶜ i).real N) ∧
    ∃ k, originalSetwiseRead (P k)∈closure (originalSetwiseTrace P p) ∧
        overlapDistance (P i) (P k)=
          (baseCutLifts P p B.regionᶜ i).real N+(∫⁻ x in B.region,(1-H.mass 0 x) ∂μ).toReal ∧
        ∀ j, originalSetwiseRead (P j)∈closure (originalSetwiseTrace P p) →
          overlapDistance (P i) (P k)≤overlapDistance (P i) (P j)
  convex_sequence_distance : ∀ i (F : TraceFragmentDensityChart P p (P i)),
    ∃ k, originalSetwiseRead (P k)∈seqClosure (originalSetwiseConvTrace P p) ∧
      overlapDistance (P i) (P k)=(∫⁻ x,(1-∑' q,F.mass q x) ∂μ).toReal ∧
      ∀ j, originalSetwiseRead (P j)∈seqClosure (originalSetwiseConvTrace P p) →
        overlapDistance (P i) (P k)≤overlapDistance (P i) (P j)
  extreme_sequence_distance : ∀ i (F : TraceFragmentDensityChart P p (P i))
    (H : LargestFiniteWeightHead F.mass 1),
    ∃ k, originalSetwiseRead (P k)∈seqClosure (originalSetwiseTrace P p) ∧
      overlapDistance (P i) (P k)=
        (∫⁻ x in B.regionᶜ,(1-∑' q,F.mass q x) ∂μ).toReal+
        (∫⁻ x in B.region,(1-H.mass 0 x) ∂μ).toReal ∧
      ∀ j, originalSetwiseRead (P j)∈seqClosure (originalSetwiseTrace P p) →
        overlapDistance (P i) (P k)≤overlapDistance (P i) (P j)

include hp hP hFull in
/-- The exact numbered 11.6.1, label geo:t:pur, for a full family on
arbitrary measurable spaces with one extreme, as in the printed setup. -/
theorem printed_11_6_1_sequences_and_nets (e₀ : TraceLiftIndex P p) :
    ∃ B : ActualBaseAtoms μ, PrintedSequencesAndNets P p μ B := by
  obtain ⟨B⟩ := actualBaseAtoms_exists μ
  refine ⟨B,⟨fun _ hC => traceAvailability_extreme_attains hp hP hFull e₀ hC,
    originalSetwiseConvTrace_net_iff hp hP hFull e₀,
    originalSetwiseTrace_net_iff hp hP hFull B e₀,
    originalSetwiseConvTrace_sequence_iff hp hP hFull e₀,
    originalSetwiseTrace_sequence_iff hp hP hFull B e₀,
    ?_,
    nearest_conv_trace_setwiseClosure hp hP hFull e₀,
    nearest_single_trace_setwiseClosure_full_deficit hp hP hFull B e₀,
    nearest_conv_trace_sequenceClosure hp hP hFull e₀,
    nearest_single_trace_sequenceClosure hp hP hFull B e₀⟩⟩
  intro i
  obtain ⟨F⟩ := traceFragmentDensityChart_exists hp hP i e₀
  obtain ⟨H⟩ := largestFiniteWeightHead_exists F.mass F.measurable_mass
    (fun x => ne_top_of_le_ne_top (by simp) (F.sum_le_one x)) 1
  exact ⟨F,H⟩

#print axioms nearest_conv_trace_setwiseClosure
#print axioms nearest_single_trace_setwiseClosure_full_deficit
#print axioms printed_11_6_1_sequences_and_nets
end
end InvariantsAndUniversality.MeasureGeometry
