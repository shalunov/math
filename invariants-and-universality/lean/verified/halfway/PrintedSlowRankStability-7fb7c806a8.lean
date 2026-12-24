module
public import PrintedAllAndDistributedRankRates
import all PrintedAllAndDistributedRankRates

public section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology BigOperators

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1550000

abbrev OddsRaggedSurface (k : ℕ→ℕ) := {x : ℕ×ℕ // x.2<k x.1}

def oddsRaggedBase {k : ℕ→ℕ} (x : OddsRaggedSurface k) : ℕ := x.val.1

theorem oddsRaggedBase_measurable {k : ℕ→ℕ} : Measurable (oddsRaggedBase (k:=k)) :=
  measurable_fst.comp measurable_subtype_coe

abbrev OddsRaggedNominal (k : ℕ→ℕ) (ν : Measure ℕ) :=
  {η : ProbabilityMeasure (OddsRaggedSurface k) |
    (η : Measure (OddsRaggedSurface k)).map oddsRaggedBase=ν}

def oddsRaggedLaw {k : ℕ→ℕ} {ν : Measure ℕ} (i : OddsRaggedNominal k ν) :
    Measure (OddsRaggedSurface k) := i.val

instance oddsRaggedLaw_probability {k : ℕ→ℕ} {ν : Measure ℕ} (i : OddsRaggedNominal k ν) :
    IsProbabilityMeasure (oddsRaggedLaw i) := i.val.2

theorem oddsRaggedLaw_base {k : ℕ→ℕ} {ν : Measure ℕ} (i : OddsRaggedNominal k ν) :
    (oddsRaggedLaw i).map oddsRaggedBase=ν := i.property

theorem oddsRaggedLaw_complete (k : ℕ→ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    GeneratedCompleteLiftFamily (@oddsRaggedLaw k ν) oddsRaggedBase ν := by
  intro u _ _ h
  letI : IsProbabilityMeasure u := ⟨by
    have he := congrArg (fun η : Measure ℕ=>η univ) h
    simpa only [Measure.map_apply oddsRaggedBase_measurable MeasurableSet.univ,
      preimage_univ,measure_univ] using he⟩
  exact ⟨⟨⟨u,inferInstance⟩,h⟩,rfl⟩

noncomputable def oddsRaggedNominal_of_section {k : ℕ→ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (f : ℕ→OddsRaggedSurface k) (hf : ∀ j,oddsRaggedBase (f j)=j) :
    OddsRaggedNominal k ν := by
  have hm : Measurable f := measurable_of_countable f
  have hP : IsProbabilityMeasure (ν.map f) := ⟨by rw [Measure.map_apply hm MeasurableSet.univ,
    preimage_univ,measure_univ]⟩
  refine ⟨⟨ν.map f,hP⟩,?_⟩
  change (ν.map f).map oddsRaggedBase=ν
  rw [Measure.map_map oddsRaggedBase_measurable hm,show oddsRaggedBase ∘ f=id from funext hf,Measure.map_id]

theorem oddsRaggedNominal_nonempty {k : ℕ→ℕ} (hk : ∀ j,0<k j)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] : Nonempty (OddsRaggedNominal k ν) :=
  ⟨oddsRaggedNominal_of_section ν (fun j=>⟨(j,0),hk j⟩) (fun _=>rfl)⟩

theorem oddsRagged_point_control {k : ℕ→ℕ} (hk : ∀ j,0<k j)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (j : ℕ) (x : OddsRaggedSurface k)
    (hx : oddsRaggedBase x=j) (hν : 0<ν {j}) :
    CountablyGeneratedAC (@oddsRaggedLaw k ν) (ν {j} • Measure.dirac x) := by
  let f (i : ℕ) : OddsRaggedSurface k := if i=j then x else ⟨(i,0),hk i⟩
  have hf (i : ℕ) : oddsRaggedBase (f i)=i := by
    by_cases hi : i=j
    · subst i
      simpa [f] using hx
    · simp [f,hi,oddsRaggedBase]
  let i := oddsRaggedNominal_of_section ν f hf
  have hFX : f j=x := by simp [f]
  apply (CountablyGeneratedAC.generator (@oddsRaggedLaw k ν) i).trans_ac
  intro D hD
  have hNot : x∉D := by
    intro hXin
    have hPos : ν {j}≤oddsRaggedLaw i D := by
      unfold i oddsRaggedLaw oddsRaggedNominal_of_section
      change ν {j}≤(ν.map f) D
      rw [Measure.map_apply (measurable_of_countable f) (Set.to_countable _).measurableSet]
      exact measure_mono (singleton_subset_iff.mpr (show f j∈D from hFX ▸ hXin))
    exact hν.not_ge (hPos.trans_eq hD)
  rw [Measure.smul_apply,Measure.dirac_apply' _ (Set.to_countable _).measurableSet,
    Set.indicator_of_notMem hNot,smul_zero]

theorem oddsRagged_literal_rank {k : ℕ→ℕ} (hk : ∀ j,0<k j)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν : ∀ j,0<ν {j}) (n : ℕ) :
    ObservationRankLevel (@oddsRaggedLaw k ν) oddsRaggedBase ν
      {C | MeasurableSet C} n {j | n≤k j} := by
  classical
  refine ⟨(Set.to_countable _).measurableSet,fun D hD=>?_⟩
  constructor
  · intro h
    obtain ⟨j,hjD,hjk⟩ : ∃ j : ℕ,j∈D ∧ n≤k j := by
      by_contra! H
      have hz : D∩{j | n≤k j}=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun j hj=>(H j hj.1).not_ge hj.2
      exact h.ne' (by rw [hz,measure_empty])
    let x (i : Fin n) : OddsRaggedSurface k := ⟨(j,i.val),i.isLt.trans_le hjk⟩
    let T (i : Fin n) : Set (OddsRaggedSurface k) := {x i}
    refine ⟨{j},singleton_subset_iff.mpr hjD,measurableSet_singleton _,hν j,T,
      fun i=>show MeasurableSet (T i) from measurableSet_singleton _,?_,?_⟩
    · intro i l hil
      refine Set.disjoint_singleton.2 (fun h=>hil (Fin.ext ?_))
      exact congrArg (fun y : OddsRaggedSurface k=>y.val.2) h
    · intro i
      let ρ : Measure (OddsRaggedSurface k) := ν {j} • Measure.dirac (x i)
      refine ⟨ρ,⟨oddsRagged_point_control hk ν j (x i) rfl (hν j),?_⟩,?_⟩
      · change (ν {j} • Measure.dirac (x i)).map oddsRaggedBase=ν.restrict {j}
        rw [Measure.map_smul _ oddsRaggedBase_measurable.aemeasurable,
          Measure.map_dirac' oddsRaggedBase_measurable,Measure.restrict_singleton]
        rfl
      · change (ν {j} • Measure.dirac (x i)) ({x i}ᶜ)=0
        rw [Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _).compl]
        simp
  · rintro ⟨D',hDD,hD',hDpos,C,hC,hDix,hRow⟩
    obtain ⟨j,hj⟩ : D'.Nonempty := by
      by_contra! H
      exact hDpos.ne' (by rw [H,measure_empty])
    have hEach (i : Fin n) : ∃ x : OddsRaggedSurface k, oddsRaggedBase x=j ∧ x∈C i := by
      obtain ⟨ρ,hρ,hZero⟩ := hRow i
      have hNat : ρ (oddsRaggedBase ⁻¹' {j})=ν {j} := by
        rw [←Measure.map_apply oddsRaggedBase_measurable (measurableSet_singleton _),
          hρ.2,Measure.restrict_apply (measurableSet_singleton _),
          inter_eq_left.mpr (singleton_subset_iff.mpr hj)]
      by_contra! H
      have hz : ρ (oddsRaggedBase ⁻¹' {j})=0 := measure_mono_null
        (fun x hx=>H x (mem_singleton_iff.mp hx)) hZero
      exact (hν j).ne' (hNat.symm.trans hz)
    choose x hx hxc using hEach
    let f (i : Fin n) : Fin (k j) := ⟨(x i).val.2,by
      have h := (x i).property
      have hh := hx i
      change (x i).val.1=j at hh
      simpa only [hh] using h⟩
    have hf : Injective f := by
      intro i l he
      by_contra! h
      have hxE : x i=x l := Subtype.ext (Prod.ext ((hx i).trans (hx l).symm)
        (congrArg Fin.val he))
      exact disjoint_left.mp (hDix h) (hxc i) (hxE.symm ▸ hxc l)
    have hLe := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hLe
    exact (hν j).trans_le (measure_mono (singleton_subset_iff.mpr ⟨hDD hj,hLe⟩))

#print axioms oddsRagged_literal_rank
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1450000

def oddsSlowBase : Measure ℕ :=
  Measure.sum (fun j : ℕ => (2⁻¹ : ℝ≥0∞)^(j+1) • Measure.dirac j)

theorem oddsSlowBase_atom (j : ℕ) : oddsSlowBase {j}=(2⁻¹ : ℝ≥0∞)^(j+1) := by
  rw [oddsSlowBase,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single j]
  · rw [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_singleton j),smul_eq_mul,mul_one]
  · intro i hi
    rw [Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hi]

instance oddsSlowBase_probability : IsProbabilityMeasure oddsSlowBase := by
  refine ⟨?_⟩
  rw [oddsSlowBase,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,pow_succ,ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric_two]
  exact ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top

theorem oddsSlowBase_atom_positive (j : ℕ) : 0<oddsSlowBase {j} := by
  rw [oddsSlowBase_atom]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))

theorem oddsSlowBase_real_atom (j : ℕ) :
    oddsSlowBase.real {j}=(1/(2:ℝ))^(j+1) := by
  rw [measureReal_def,oddsSlowBase_atom,ENNReal.toReal_pow,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,one_div]

theorem oddsSlowBase_real_atom_tends_zero :
    Tendsto (fun j : ℕ=>oddsSlowBase.real {j}) atTop (𝓝 0) := by
  simp_rw [oddsSlowBase_real_atom,pow_succ]
  have h : Tendsto (fun j : ℕ=>(1/(2:ℝ))^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_mul] using h.mul_const (1/(2:ℝ))

theorem oddsSlowBase_ae_to_all {f : ℕ→Prop} (h : ∀ᵐ j ∂oddsSlowBase,f j) (j : ℕ) : f j := by
  by_contra! hj
  exact (oddsSlowBase_atom_positive j).ne' (measure_mono_null (singleton_subset_iff.mpr hj) (ae_iff.mp h))

theorem oddsRagged_rank_levels_eq {k : ℕ→ℕ} (hk : ∀ j,0<k j) {R : ℕ→Set ℕ}
    (hR : ∀ n,ObservationRankLevel (@oddsRaggedLaw k oddsSlowBase) oddsRaggedBase oddsSlowBase
      {C | MeasurableSet C} n (R n)) :
    ∀ n,R n={j|n≤k j} := by
  intro n
  have hLevel := oddsRagged_literal_rank hk oddsSlowBase oddsSlowBase_atom_positive n
  ext j
  have hL := (hR n).2 {j} (measurableSet_singleton _)
  have hC := hLevel.2 {j} (measurableSet_singleton _)
  have he := hL.trans hC.symm
  by_cases h₁ : j∈R n
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h₁)] at he
    have hp := he.mp (oddsSlowBase_atom_positive j)
    refine ⟨fun _=> ?_,fun _=>h₁⟩
    by_contra! h
    have he' : {j}∩{i | n≤k i}=∅ := by
      exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.2 h)
    exact hp.ne' (by rw [he',measure_empty])
  · have he' : {j}∩R n=∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.2 h₁)
    rw [he',measure_empty] at he
    refine ⟨fun h=>False.elim (h₁ h),fun h=>?_⟩
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr h)] at he
    exact False.elim (lt_irrefl (0:ℝ≥0∞) (he.mpr (oddsSlowBase_atom_positive j)))

theorem oddsRagged_rank_finite_all {k : ℕ→ℕ} (hk : ∀ j,2≤k j) {R : ℕ→Set ℕ}
    (hR : ∀ n,ObservationRankLevel (@oddsRaggedLaw k oddsSlowBase) oddsRaggedBase oddsSlowBase
      {C | MeasurableSet C} n (R n)) :
    fairFiniteRankPart R=univ ∧ (⋂ n,R n)=∅ := by
  have he := oddsRagged_rank_levels_eq (fun j=>zero_lt_two.trans_le (hk j)) hR
  constructor
  · apply eq_univ_of_forall
    intro j
    have hj2 := hk j
    refine mem_iUnion.mpr ⟨k j-2,?_⟩
    rw [fairFiniteRankStratum,he,he]
    exact ⟨by change k j-2+2≤k j; omega, by change ¬k j-2+3≤k j; omega⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hh := mem_iInter.mp hj (k j+1)
    rw [he] at hh
    change k j+1≤k j at hh
    omega

theorem oddsRagged_logRank {k : ℕ→ℕ} (hk : ∀ j,2≤k j) {R : ℕ→Set ℕ}
    (hAnti : Antitone R)
    (hR : ∀ n,ObservationRankLevel (@oddsRaggedLaw k oddsSlowBase) oddsRaggedBase oddsSlowBase
      {C | MeasurableSet C} n (R n)) (j : ℕ) :
    fairFiniteRankLogTwo R j=Real.log (k j)/Real.log 2 := by
  have he := oddsRagged_rank_levels_eq (fun j=>zero_lt_two.trans_le (hk j)) hR
  have hj2 := hk j
  have hj : j∈fairFiniteRankStratum R (k j-2) := by
    rw [fairFiniteRankStratum,he,he]
    exact ⟨by change k j-2+2≤k j; omega, by change ¬k j-2+3≤k j; omega⟩
  rw [fairFiniteRankLogTwo_spec hAnti hj,show k j-2+2=k j by omega]

#print axioms oddsRagged_rank_finite_all
#print axioms oddsRagged_logRank
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B] [Nonempty Y]
variable {P : Y→Measure S} [∀ i,IsFiniteMeasure (P i)]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1450000

theorem fairCoinD1_le_D2 {R : ℕ→Set B} (hR : ∀ n,MeasurableSet (R n)) (ε : ℝ) (hε : 0≤ε) :
    sSup (oddsDistributedAllocationSet μ R ε)≤fairCoinD2 μ R ε := by
  have hNE : (oddsDistributedAllocationSet μ R ε).Nonempty := by
    refine ⟨0,fun _=>0,measurable_const,(fun _=>⟨le_rfl,zero_le_one⟩),?_,?_⟩
    · simpa using hε
    · simp
  apply csSup_le hNE
  rintro w ⟨d,hd,hD,hb,rfl⟩
  apply fairCoinD2_left_test μ hR d hd hD
  have hI := threshold_real_bounded_integrable (μ.restrict (fairFiniteRankPart R)) hd hD
  have hI₂ : Integrable (fun x=>(d x)^2) (μ.restrict (fairFiniteRankPart R)) :=
    threshold_real_bounded_integrable _ (hd.pow_const 2)
      (fun x=>⟨sq_nonneg _,pow_le_one₀ (hD x).1 (hD x).2⟩)
  exact (integral_mono hI₂ hI (fun x=>by nlinarith [mul_nonneg (hD x).1 (sub_nonneg.mpr (hD x).2)])).trans hb

theorem fairCoinD1_right_limit {R : ℕ→Set B} (hR : ∀ n,MeasurableSet (R n)) :
    Tendsto (fun ε=>sSup (oddsDistributedAllocationSet μ R ε)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (fairCoinD2_tendsto μ hR)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact oddsDistributedAllocation_nonneg (show 0<x from hx).le
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact fairCoinD1_le_D2 hR x (show 0<x from hx).le

theorem nonnegative_linear_rate_right_limit (f : ℝ→ℝ) (hf : ∀ x>0,0≤f x) (h : RateAtZero f id) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,δ,hδ,hb⟩ := h
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 δ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ,hδ,Subset.rfl⟩
  have hG : Tendsto (fun x : ℝ=>C*x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using tendsto_const_nhds.mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
  · filter_upwards [he] with x hx
    exact hf x hx.1
  · filter_upwards [he] with x hx
    exact hb x hx

theorem oddsAll_right_limit_when_weakCompact (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : Antitone R)
    (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (hU : μ (⋂ n,R n)=0) (strict : Bool) :
    Tendsto (oddsAllModulus hp P μ R strict) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let E := Ioc (0:ℝ) 1
  have hM : (volume : Measure ℝ) E=1 := by simp [E,Real.volume_Ioc]
  have h0 : 0<(volume : Measure ℝ) E := by rw [hM]; exact zero_lt_one
  let σ := normalizedLebesgueOdds E
  letI : IsProbabilityMeasure σ := normalizedLebesgueOdds_probability E h0 (by rw [hM]; exact ENNReal.one_ne_top)
  have hσ : σ (Icc (0:ℝ) 1)ᶜ=0 := normalizedLebesgueOdds_supported (E:=E) Subset.rfl
  obtain ⟨b₀,hb₀,hPos⟩ := odds_positive_anchor_band σ (normalizedLebesgueOdds_positive (E:=E) Subset.rfl
    h0 (by rw [hM]; exact ENNReal.one_ne_top))
  let k := 2/(σ.real (Icc b₀ 1))
  let C₁ := oddsUpperConstant₁ 1 b₀ k
  let C₂ := oddsUpperConstant₂ 1 b₀ k
  let J := distributedFiniteRateTerm μ R σ 1
  let D (ε : ℝ) := sSup (oddsDistributedAllocationSet μ R ε)
  have hJr : RateAtZero J id := by
    have he := (distributedFiniteRate_rateAtZero_iff (R:=R) μ σ 1 1).mpr
      (Or.inr (by
        simp only [Real.rpow_one]
        exact normalizedLebesgueOdds_path_linear (b:=1) zero_lt_one (E:=E) Subset.rfl h0))
    exact (by simpa only [Real.rpow_one] using he : RateAtZero J (fun ε=>ε))
  have hJ := nonnegative_linear_rate_right_limit J (fun x _=>distributedFiniteRateTerm_nonneg R σ 1 x) hJr
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := fairCoinD1_right_limit (fun n=>(hLevel n).1)
  have hUpper : Tendsto (fun ε=>C₁*D ε+C₂*J ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds.mul hD).add (tendsto_const_nhds.mul hJ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
  · exact Eventually.of_forall (fun x=>oddsAllModulus_nonneg hp strict x)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hA := odds_distributed_modulus_upper hp hP hFull hLevel hR z strict σ hb₀ hPos hσ (show 0<x from hx)
    change _≤(μ (⋂ n,R n)).toReal+C₁*D x+C₂*J x at hA
    rw [hU,ENNReal.toReal_zero,zero_add] at hA
    exact (oddsAll_le_distributed hp hP strict σ x).trans hA

#print axioms oddsAll_right_limit_when_weakCompact
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1700000

theorem oddsSlowBase_small_scales (ψ : ℝ→ℝ)
    (hψ : Tendsto ψ (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ k : ℕ→ℕ,(∀ j,2≤k j) ∧
      ∀ j,let ε := oddsSlowBase.real {j}/(Real.log (k j)/Real.log 2)
        0<ε ∧ ε<(oddsSlowBase.real {j})^2 ∧ ψ ε<(oddsSlowBase.real {j})^2 := by
  have H (j : ℕ) : ∃ n : ℕ,2≤n ∧
      0<oddsSlowBase.real {j}/(Real.log n/Real.log 2) ∧
      oddsSlowBase.real {j}/(Real.log n/Real.log 2)<(oddsSlowBase.real {j})^2 ∧
      ψ (oddsSlowBase.real {j}/(Real.log n/Real.log 2))<(oddsSlowBase.real {j})^2 := by
    let m := oddsSlowBase.real {j}
    have hm : 0<m := ENNReal.toReal_pos (oddsSlowBase_atom_positive j).ne' (measure_ne_top _ _)
    have hms : 0<m^2 := sq_pos_of_pos hm
    have he : ∀ᶠ ε in 𝓝[>] (0:ℝ),ψ ε<m^2 := (tendsto_order.mp hψ).2 _ hms
    obtain ⟨δ,hδ,hD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    let c := min δ (m^2)
    have hc : 0<c := lt_min hδ hms
    have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp ((m/c)*Real.log 2))
    let k := n+2
    have hk : Real.exp ((m/c)*Real.log 2)<(k:ℝ) :=
      hn.trans_le (by exact_mod_cast (show n≤k by dsimp [k]; omega))
    have hh := Real.log_lt_log (Real.exp_pos _) hk
    rw [Real.log_exp] at hh
    have hRate : m/c<Real.log (k:ℝ)/Real.log 2 := (lt_div_iff₀ hL).2 hh
    have hR0 : 0<Real.log (k:ℝ)/Real.log 2 := (div_pos hm hc).trans hRate
    have hε : m/(Real.log (k:ℝ)/Real.log 2)<c := (div_lt_iff₀ hR0).2
      (((div_lt_iff₀ hc).mp hRate).trans_eq (mul_comm _ _))
    have hε0 : 0<m/(Real.log (k:ℝ)/Real.log 2) := div_pos hm hR0
    exact ⟨k,by dsimp [k]; omega,hε0,hε.trans_le (min_le_right _ _),
      hD ⟨hε0,hε.trans_le (min_le_left _ _)⟩⟩
  choose k hk using H
  exact ⟨k,fun j=>(hk j).1,fun j=>(hk j).2⟩

theorem oddsSlow_linear_singleton_lower (r : ℕ→ℝ) (hr : Measurable r) (hr0 : ∀ j,0≤r j)
    (j : ℕ) (hR : 1≤r j) :
    oddsSlowBase.real {j}≤linearRankAllocation oddsSlowBase r (oddsSlowBase.real {j}/r j) := by
  let d := ({j}:Set ℕ).indicator (fun _=>1/r j)
  have hT : 0<r j := zero_lt_one.trans_le hR
  have hT' : 1/r j∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_iff₀ hT).2 (by simpa using hR)⟩
  apply le_csSup (linearRankAllocation_bdd oddsSlowBase r hr hr0 _)
  refine ⟨d,measurable_const.indicator (measurableSet_singleton _),?_,?_,?_⟩
  · intro x
    by_cases hx : x=j
    · subst x
      simpa [d] using hT'
    · simp [d,hx]
  · unfold d
    rw [integral_indicator (measurableSet_singleton _),integral_const,measureReal_def,
      Measure.restrict_apply_univ,smul_eq_mul]
    exact le_of_eq (by simp [measureReal_def,div_eq_mul_inv])
  · have he : (fun x=>min 1 (r x*d x))=({j}:Set ℕ).indicator (fun _=>(1:ℝ)) := by
      funext x
      by_cases hx : x=j
      · subst x
        simp [d,hT.ne']
      · simp [d,hx]
    rw [he,integral_indicator (measurableSet_singleton _),integral_const]
    simp only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]

theorem printed_slow_odds_stability (ψ : ℝ→ℝ) (_hψPos : ∀ t>0,0<ψ t)
    (hψ : Tendsto ψ (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ (k : ℕ→ℕ) (R : ℕ→Set ℕ),
      (∀ j,2≤k j) ∧ Antitone R ∧
      (∀ n,ObservationRankLevel (@oddsRaggedLaw k oddsSlowBase) oddsRaggedBase oddsSlowBase
        {C | MeasurableSet C} n (R n)) ∧
      IsCompact (range (fun y : OddsRaggedNominal k oddsSlowBase=>physicalWeakRead (oddsRaggedLaw y))) ∧
      (∀ strict : Bool,
        let A := oddsAllModulus oddsRaggedBase_measurable (@oddsRaggedLaw k oddsSlowBase) oddsSlowBase R strict
        Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0) ∧ ¬Asymptotics.IsBigO (𝓝[>] (0:ℝ)) A ψ) := by
  obtain ⟨k,hk,hSmall⟩ := oddsSlowBase_small_scales ψ hψ
  letI : Nonempty (OddsRaggedNominal k oddsSlowBase) :=
    oddsRaggedNominal_nonempty (fun j=>zero_lt_two.trans_le (hk j)) oddsSlowBase
  let P := @oddsRaggedLaw k oddsSlowBase
  let p := @oddsRaggedBase k
  have hp : Measurable p := oddsRaggedBase_measurable
  have hP : ∀ i,(P i).map p=oddsSlowBase := oddsRaggedLaw_base
  have hFull : GeneratedCompleteLiftFamily P p oddsSlowBase := oddsRaggedLaw_complete _ _
  obtain ⟨R,hR,hLevel,⟨z⟩⟩ := finiteSimplex_positive P hp oddsSlowBase hP hFull
  obtain ⟨hV,hU⟩ := oddsRagged_rank_finite_all hk hLevel
  have hWeak := (weakCompact_iff_literal_infinite_rank P hp oddsSlowBase hP hFull hLevel).mpr
    (by rw [hU,measure_empty])
  refine ⟨k,R,hk,hR,hLevel,hWeak,fun strict=>⟨?_,?_⟩⟩
  · exact oddsAll_right_limit_when_weakCompact hp hP hFull hR hLevel z (by rw [hU,measure_empty]) strict
  let A := oddsAllModulus hp P oddsSlowBase R strict
  let c := Real.log 2/16
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let ε (j : ℕ) := oddsSlowBase.real {j}/(Real.log (k j)/Real.log 2)
  have hA (x : ℝ) (_hx : 0<x) : 0≤A x := oddsAllModulus_nonneg hp strict x
  change ¬Asymptotics.IsBigO (𝓝[>] (0:ℝ)) A ψ
  rw [←nonnegative_rate_iff_bigO A ψ hA (fun t ht=>(_hψPos t ht).le)]
  rintro ⟨C,hC,δ,hδ,hRate⟩
  have hM := oddsSlowBase_real_atom_tends_zero
  have hM₁ : ∀ᶠ j in atTop, oddsSlowBase.real {j}<c/C :=
    (tendsto_order.mp hM).2 _ (div_pos hc hC)
  have hMS : Tendsto (fun j : ℕ=>(oddsSlowBase.real {j})^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ)≠0)] using hM.pow 2
  have hM₂ : ∀ᶠ j in atTop, (oddsSlowBase.real {j})^2<δ :=
    (tendsto_order.mp hMS).2 _ hδ
  obtain ⟨j,hj₁,hj₂⟩ := (hM₁.and hM₂).exists
  have hBest := hRate (ε j) ⟨(hSmall j).1,(hSmall j).2.1.trans hj₂⟩
  let r := fairFiniteRankLogTwo R
  have hLog : r j=Real.log (k j)/Real.log 2 := oddsRagged_logRank hk hR hLevel j
  have hJ : j∈fairFiniteRankPart R := by rw [hV]; exact mem_univ _
  have hRj := fairRankLogTwo_one_on_finite_rank hR hJ
  have hF := oddsSlow_linear_singleton_lower r (fairFiniteRankLogTwo_measurable (fun n=>(hLevel n).1))
    fairFiniteRankLogTwo_nonneg j hRj
  rw [hLog] at hF
  have hLo := oddsAll_rank_allocation_lower hp hP hFull hR hLevel z strict (ε:=ε j) (hSmall j).1.le
  rw [fairCoinD1_is_linearRankAllocation,hV,Measure.restrict_univ] at hLo
  have hh : c*oddsSlowBase.real {j}≤A (ε j) :=
    (mul_le_mul_of_nonneg_left hF hc.le).trans hLo
  have hT : C*ψ (ε j)<C*(oddsSlowBase.real {j})^2 :=
    mul_lt_mul_of_pos_left (hSmall j).2.2 hC
  have hm : 0<oddsSlowBase.real {j} :=
    ENNReal.toReal_pos (oddsSlowBase_atom_positive j).ne' (measure_ne_top _ _)
  have hj : oddsSlowBase.real {j}*C<c := (lt_div_iff₀ hC).mp hj₁
  have hContr : C*(oddsSlowBase.real {j})^2<c*oddsSlowBase.real {j} := by
    nlinarith [mul_lt_mul_of_pos_right hj hm]
  exact (hh.trans hBest).not_gt (hT.trans hContr)

#print axioms printed_slow_odds_stability
end
end InvariantsAndUniversality.MeasureGeometry
