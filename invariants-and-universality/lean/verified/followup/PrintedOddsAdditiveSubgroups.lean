module
public import Solution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import QuotaFeas
import all QuotaFeas
public import CompactMoving
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import SharpRepairBorelExactBandCover
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Bochner.Set

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Order.Filter.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Analysis.SpecificLimits.Basic

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section
open scoped Classical BigOperators ENNReal NNReal Topology
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.Quotas
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section CylinderPrices
variable {X : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  {I : Type*} {Y : I→Type*} [∀ i,TopologicalSpace (Y i)]
  [∀ i,MeasurableSpace (Y i)] [∀ i,BorelSpace (Y i)]

abbrev OpenCylinder (Y : I→Type*) [∀ i,TopologicalSpace (Y i)] :=
  Σ i, {U : Set (Y i) // IsOpen U}

theorem closed_probability_real_usc (E : Set X) (hE : IsClosed E) :
    UpperSemicontinuous (fun p : ProbabilityMeasure X => (p : Measure X).real E) := by
  intro p y hy
  have ht : 0 < y - (p : Measure X).real E := sub_pos.mpr hy
  have H := InvariantsUniversality.Transport.FiniteObservable.eventually_measureReal_cthickening_lt_of_tendsto
    (tendsto_id (x := 𝓝 p)) hE (r := fun _ => (0 : ℝ)) tendsto_const_nhds ht
  have hc : (p : Measure X).real E + (y - (p : Measure X).real E) = y := by linarith
  simpa only [id_eq, Metric.cthickening_zero, hE.closure_eq, hc] using H

theorem prob_mix_measureReal (p q : ProbabilityMeasure X) (a b : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    ∃ r : ProbabilityMeasure X,∀ E, (r : Measure X).real E=
      a*(p : Measure X).real E+b*(q : Measure X).real E := by
  let R : Measure X := ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X)
  have hR : IsProbabilityMeasure R := ⟨by
    simp only [R,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [←ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]⟩
  refine ⟨⟨R,hR⟩,fun E => ?_⟩
  change R.real E=_
  simp only [R,measureReal_def,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]

theorem le_of_open_measure_budget {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (p q : Measure Z) [Measure.OuterRegular q] (h : ∀ U, IsOpen U → p U≤q U) : p≤q := by
  rw [Measure.le_iff]
  intro E hE
  rw [E.measure_eq_iInf_isOpen q]
  apply le_iInf
  intro U
  apply le_iInf
  intro hsub
  apply le_iInf
  intro ho
  exact (measure_mono hsub).trans (h U ho)

set_option maxHeartbeats 1500000 in
theorem positive_finite_open_cylinder_price
    (f : ∀ i,X→Y i) (hf : ∀ i,Continuous (f i))
    (μ : ∀ i,Measure (Y i)) [∀ i,IsFiniteMeasure (μ i)] [∀ i,Measure.OuterRegular (μ i)]
    (M : ℝ≥0)
    (hno : ¬∃ p : ProbabilityMeasure X,∀ i,Measure.map (f i) (p : Measure X)≤M • μ i) :
    ∃ r : OpenCylinder Y→₀ℚ,(∀ j,0≤r j) ∧ ∀ x : X,
      (M : ℝ) * quotaWeight r (fun j => (μ j.1).real j.2.val) <
        quotaWeight r (fun j => if f j.1 x∈j.2.val then 1 else 0) := by
  letI : Nonempty (ProbabilityMeasure X) := ⟨⟨Measure.dirac (Classical.choice ‹Nonempty X›),inferInstance⟩⟩
  let J := OpenCylinder Y
  let g (j : J) (p : ProbabilityMeasure X) :=
    (p : Measure X).real ((f j.1) ⁻¹' j.2.val)ᶜ
  let c (j : J) := 1-(M : ℝ)*(μ j.1).real j.2.val
  have hg (j : J) : UpperSemicontinuous (g j) :=
    closed_probability_real_usc _ ((j.2.property.preimage (hf j.1)).isClosed_compl)
  have hmix : JointQuotaMix g := by
    intro p q a b ha hb hab
    obtain ⟨r,hr⟩ := prob_mix_measureReal p q a b ha hb hab
    exact ⟨r,fun j => (hr ((f j.1)⁻¹' j.2.val)ᶜ).ge⟩
  have hbad : ¬∃ p, ∀ j,c j≤g j p := by
    rintro ⟨p,hp⟩
    apply hno
    refine ⟨p,fun i => ?_⟩
    apply le_of_open_measure_budget
    intro U hU
    have hu := hp ⟨i,⟨U,hU⟩⟩
    change 1-(M : ℝ)*(μ i).real U≤(p : Measure X).real ((f i)⁻¹' U)ᶜ at hu
    rw [measureReal_compl (hU.measurableSet.preimage (hf i).measurable)] at hu
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one] at hu
    rw [Measure.map_apply (hf i).measurable hU.measurableSet,Measure.smul_apply]
    change (p : Measure X) ((f i)⁻¹' U)≤(M : ℝ≥0∞)*μ i U
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal]
    linarith
  have hprice : ¬∀ r : J→₀ℚ,(∀ j,0≤r j) →
      ∃ p : ProbabilityMeasure X,quotaWeight r c≤quotaWeight r (fun j => g j p) :=
    fun h => hbad ((compact_quotas_iff_rational_tests g c hg hmix).2 h)
  push Not at hprice
  obtain ⟨r,hr,hbadR⟩ := hprice
  refine ⟨r,hr,fun x => ?_⟩
  let p : ProbabilityMeasure X := ⟨Measure.dirac x,inferInstance⟩
  have hp := hbadR p
  have hf' (j : J) : g j p=1-(if f j.1 x∈j.2.val then 1 else 0 : ℝ) := by
    change (Measure.dirac x).real ((f j.1)⁻¹' j.2.val)ᶜ=_
    rw [measureReal_compl (j.2.property.measurableSet.preimage (hf j.1).measurable)]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,sub_right_inj]
    rw [Measure.dirac_apply' _ (j.2.property.measurableSet.preimage (hf j.1).measurable)]
    by_cases h : f j.1 x∈j.2.val <;> simp [Set.indicator,h]
  simp only [quotaWeight,Finsupp.sum,Rat.smul_def,hf',c,mul_sub,
    Finset.sum_sub_distrib,mul_one,sub_lt_sub_iff_left] at hp
  change (M : ℝ)*quotaWeight r (fun j => (μ j.1).real j.2.val) <
    quotaWeight r (fun j => if f j.1 x∈j.2.val then 1 else 0)
  simp only [quotaWeight,Finsupp.sum,Rat.smul_def,Finset.mul_sum]
  convert hp using 2
  ring

end CylinderPrices
section RealStrips
variable {X : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  {I : Type*} [Fintype I]

abbrev RealCylinder (I : Type*) := OpenCylinder (fun _ : I => ℝ)

noncomputable def coordinatePriceTerm (r : RealCylinder I→₀ℚ) (i : I) (j : RealCylinder I) : ℝ→ℝ :=
  if j.1=i then j.2.val.indicator (fun _ => (r j : ℝ)) else 0

noncomputable def coordinatePrice (r : RealCylinder I→₀ℚ) (i : I) (y : ℝ) : ℝ :=
  ∑ j ∈ r.support, coordinatePriceTerm r i j y

theorem coordinatePrice_nonneg {r : RealCylinder I→₀ℚ} (hr : ∀ j,0≤r j) (i : I) (y : ℝ) :
    0≤coordinatePrice r i y := by
  unfold coordinatePrice
  apply Finset.sum_nonneg
  intro j _
  by_cases h : j.1=i
  · rw [coordinatePriceTerm,ite_eq_left h]
    exact Set.indicator_nonneg (fun x _ => Rat.cast_nonneg.2 (hr j)) y
  · simp [coordinatePriceTerm,h]

theorem coordinatePriceTerm_integrable (r : RealCylinder I→₀ℚ) (i : I) (j : RealCylinder I)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (coordinatePriceTerm r i j) μ := by
  by_cases h : j.1=i
  · simpa only [coordinatePriceTerm,ite_eq_left h] using
      ((integrable_const (μ := μ) (r j : ℝ)).indicator j.2.property.measurableSet)
  · simp only [coordinatePriceTerm,ite_eq_right h]
    exact integrable_zero _ _ _

theorem coordinatePrice_integrable (r : RealCylinder I→₀ℚ) (i : I) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (coordinatePrice r i) μ :=
  integrable_finsetSum _ (fun j _ => coordinatePriceTerm_integrable r i j μ)

theorem coordinatePrice_measurable (r : RealCylinder I→₀ℚ) (i : I) : Measurable (coordinatePrice r i) := by
  apply Finset.measurable_sum
  intro j _
  by_cases h : j.1=i
  · simpa only [coordinatePriceTerm,ite_eq_left h] using
      (measurable_const.indicator j.2.property.measurableSet :
        Measurable (j.2.val.indicator (fun _ : ℝ => (r j : ℝ))))
  · simp only [coordinatePriceTerm,ite_eq_right h]
    exact measurable_const

theorem sum_coordinatePrice_read (r : RealCylinder I→₀ℚ) (y : I→ℝ) :
    (∑ i,coordinatePrice r i (y i))=
      quotaWeight r (fun j => if y j.1∈j.2.val then 1 else 0) := by
  simp only [coordinatePrice,quotaWeight,Finsupp.sum,Rat.smul_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j.1]
  · by_cases h : y j.1∈j.2.val <;> simp [coordinatePriceTerm,Set.indicator,h]
  · intro i _ hi
    simp [coordinatePriceTerm,Ne.symm hi]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem coordinatePrice_integral_budget {r : RealCylinder I→₀ℚ} (hr : ∀ j,0≤r j)
    (μ : I→Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (i : I) :
    (∫ y, coordinatePrice r i y ∂μ i)≤quotaWeight r (fun j => (μ j.1).real j.2.val) := by
  unfold coordinatePrice
  rw [integral_finsetSum _ (fun j _ => coordinatePriceTerm_integrable r i j (μ i))]
  simp only [quotaWeight,Finsupp.sum,Rat.smul_def]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : j.1=i
  · simp only [coordinatePriceTerm,ite_eq_left h]
    rw [integral_indicator_const _ j.2.property.measurableSet]
    simp only [smul_eq_mul,h]
    exact (mul_comm _ _).le
  · simp only [coordinatePriceTerm,ite_eq_right h]
    change (∫ _ : ℝ, (0:ℝ) ∂μ i)≤_
    rw [integral_zero]
    exact mul_nonneg (Rat.cast_nonneg.2 (hr j)) measureReal_nonneg

theorem real_markov_le_integral (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ→ℝ}
    (hf : Integrable f μ) (hfn : ∀ y,0≤f y) {A : Set ℝ} (hA : MeasurableSet A)
    {t : ℝ} (ht : ∀ y∈A,t≤f y) :
    t*μ.real A≤∫ y,f y ∂μ := by
  have h := integral_mono ((integrable_const (μ := μ) t).indicator hA) hf (fun y => by
    by_cases hy : y∈A
    · simpa only [Set.indicator_of_mem hy] using ht y hy
    · simpa only [Set.indicator_of_notMem hy] using hfn y)
  rw [integral_indicator_const _ hA] at h
  simpa only [smul_eq_mul,mul_comm (μ.real A) t] using h

set_option maxHeartbeats 2000000 in
/-- Open finite prices yield actual pointwise coordinate covers of
arbitrarily small individual budget. In particular this is not a
single-coupling Lusin statement. -/
theorem small_real_coordinate_strips
    (f : I→X→ℝ) (hf : ∀ i,Continuous (f i)) (μ : I→Measure ℝ)
    [∀ i,IsFiniteMeasure (μ i)] [∀ i,Measure.OuterRegular (μ i)]
    (M : ℝ≥0) (hM : 0<M)
    (hno : ¬∃ p : ProbabilityMeasure X,∀ i,Measure.map (f i) (p : Measure X)≤M • μ i) :
    ∃ C : I→Set ℝ,
      (∀ i,MeasurableSet (C i)) ∧
      (∀ i,(μ i).real (C i)≤(Fintype.card I+1 : ℝ)/(M : ℝ)) ∧
      (∀ x,∃ i,f i x∈C i) := by
  obtain ⟨r,hr,hp⟩ := positive_finite_open_cylinder_price f hf μ M hno
  let cost := quotaWeight r (fun j => (μ j.1).real j.2.val)
  have hc0 : 0≤cost := by
    unfold cost quotaWeight Finsupp.sum
    simp only [Rat.smul_def]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (Rat.cast_nonneg.2 (hr j)) measureReal_nonneg)
  have hs (x : X) : (M : ℝ)*cost<∑ i, coordinatePrice r i (f i x) := by
    rw [sum_coordinatePrice_read]
    exact hp x
  have hm : 0<(M : ℝ) := NNReal.coe_pos.2 hM
  let N : ℝ := Fintype.card I+1
  have hN : 0<N := by positivity
  let t := (M : ℝ)*cost/N
  let C (i : I) := {x | t < coordinatePrice r i x}
  have hc (i : I) : MeasurableSet (C i) :=
    measurableSet_lt measurable_const (coordinatePrice_measurable r i)
  refine ⟨C,hc,fun i => ?_,fun x => ?_⟩
  · have hfi := coordinatePrice_integrable r i (μ i)
    have hnn := coordinatePrice_nonneg hr i
    have hi := coordinatePrice_integral_budget hr μ i
    change (∫ y,coordinatePrice r i y ∂μ i)≤cost at hi
    by_cases h0 : cost=0
    · rw [h0] at hi
      have hz := le_antisymm hi (integral_nonneg hnn)
      have hAE := (integral_eq_zero_iff_of_nonneg hnn hfi).1 hz
      have hC0 : μ i (C i)=0 := by
        have hu : ∀ᵐ y ∂μ i, y∉C i := hAE.mono (fun y hy => by simp [C,t,h0,hy])
        rwa [ae_iff,show {y | ¬ y∉C i}=C i by ext y; simp] at hu
      rw [measureReal_def,hC0,ENNReal.toReal_zero]
      exact div_nonneg hN.le hm.le
    · have hcp : 0<cost := hc0.lt_of_ne (Ne.symm h0)
      have hb := (real_markov_le_integral (μ i) hfi hnn (hc i) (fun y hy => hy.le)).trans hi
      have htp : 0<t := div_pos (mul_pos hm hcp) hN
      apply (le_div_iff₀ hm).2
      have he : (μ i).real (C i)*((M : ℝ)*cost)≤cost*N := by
        change ((M : ℝ)*cost/N)*(μ i).real (C i)≤cost at hb
        have hh := (div_le_iff₀ hN).1 (by simpa only [div_mul_eq_mul_div] using hb)
        nlinarith
      apply (le_of_mul_le_mul_right ?_ hcp)
      simpa only [N] using (show ((μ i).real (C i)*(M : ℝ))*cost≤N*cost by nlinarith)
  · by_contra hn
    have hbad (i : I) : coordinatePrice r i (f i x)≤t :=
      le_of_not_gt (fun hi => hn ⟨i,hi⟩)
    have hb := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hbad i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
    have ht : 0≤t := div_nonneg (mul_nonneg hm.le hc0) hN.le
    have hstep : (Fintype.card I : ℝ)*t≤(M : ℝ)*cost := by
      have ht' : t*N=(M : ℝ)*cost := div_mul_cancel₀ _ hN.ne'
      calc
        _ ≤ N*t := mul_le_mul_of_nonneg_right (by simp [N]) ht
        _ = _ := by rwa [mul_comm]
    exact (hs x).not_ge (hb.trans hstep)

end RealStrips
#print axioms small_real_coordinate_strips
#print axioms positive_finite_open_cylinder_price
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

open scoped Classical BigOperators ENNReal
open Set Filter MeasureTheory
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem summable_cylinder_covers_have_null_strips
    {I : Type*} [Finite I] {X : Type*} {Y : I→Type*} [∀ i,MeasurableSpace (Y i)]
    (f : ∀ i,X→Y i) (μ : ∀ i,Measure (Y i)) (C : ∀ i,ℕ→Set (Y i))
    (hC : ∀ i n,MeasurableSet (C i n))
    (hμ : ∀ i,(∑' n, μ i (C i n))≠∞)
    (hcov : ∀ n x,∃ i, f i x∈C i n) :
    ∃ D : ∀ i,Set (Y i),
      (∀ i,MeasurableSet (D i)) ∧ (∀ i,μ i (D i)=0) ∧ (∀ x,∃ i,f i x∈D i) := by
  let D (i : I) : Set (Y i) := {y | ∃ᶠ n in atTop, y∈C i n}
  have hD (i : I) : D i=⋂ n : ℕ, ⋃ m : ℕ, ⋃ _ : n≤m,C i m := by
    ext x
    simp only [D,mem_ofPred_eq,mem_iInter,mem_iUnion,frequently_atTop]
    exact ⟨fun h n => let ⟨m,hm,hmem⟩ := h n; ⟨m,hm,hmem⟩,
      fun h n => let ⟨m,hm,hmem⟩ := h n; ⟨m,hm,hmem⟩⟩
  refine ⟨D,fun i => ?_,fun i => measure_setOfPred_frequently_eq_zero (hμ i),fun x => ?_⟩
  · rw [hD]
    exact MeasurableSet.iInter (fun n => MeasurableSet.iUnion fun m =>
      MeasurableSet.iUnion (fun _ => hC i m))
  · exact frequently_exists.1 (Frequently.of_forall (fun n => hcov n x))

def signedSum {n : ℕ} (s : Fin n→Bool) (t : Fin n→ℝ) : ℝ :=
  ∑ i, if s i then t i else -t i

def SubgroupOfFiniteSignedSums (A : Set ℝ) : AddSubgroup ℝ where
  carrier := {x | ∃ (n : ℕ) (s : Fin n→Bool) (t : Fin n→ℝ), (∀ i,t i∈A) ∧ signedSum s t=x}
  zero_mem' := ⟨0,Fin.elim0,Fin.elim0,fun i => i.elim0,by simp [signedSum]⟩
  add_mem' := by
    rintro x y ⟨n,s,t,ht,rfl⟩ ⟨m,u,v,hv,rfl⟩
    refine ⟨n+m,Fin.append s u,Fin.append t v,?_,?_⟩
    · intro i
      refine Fin.addCases (m := n) (n := m) ?_ ?_ i
      · intro j
        simpa only [Fin.append_left] using ht j
      · intro j
        simpa only [Fin.append_right] using hv j
    · simp only [signedSum,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  neg_mem' := by
    rintro x ⟨n,s,t,ht,rfl⟩
    refine ⟨n,fun i => !s i,t,ht,?_⟩
    change (∑ i, if !s i then t i else -t i)=-(∑ i, if s i then t i else -t i)
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> simp

theorem subgroupClosure_le_finite_signed (A : Set ℝ) : AddSubgroup.closure A≤SubgroupOfFiniteSignedSums A := by
  rw [AddSubgroup.closure_le]
  intro x hx
  exact ⟨1,fun _ => true,fun _ => x,fun _ => hx,by simp [signedSum]⟩

/-- The countable null-strip step in the contrapositive of (ii)→(iii),
with a single actual full input domain and a single actual null output set. -/
theorem all_signed_sums_in_null_cover
    (μ ν : Measure ℝ) (B : Set ℝ) (hB : MeasurableSet B) (hBfull : μ Bᶜ=0)
    (hzero : ν {0}=0)
    (h : ∀ (n : ℕ) (s : Fin n→Bool), ∃ C : (Fin n→Set ℝ) × Set ℝ,
      (∀ i,MeasurableSet (C.1 i) ∧ μ (C.1 i)=0) ∧ MeasurableSet C.2 ∧ ν C.2=0 ∧
      ∀ t : Fin n→ℝ, (∀ i,t i∈B) →
        (∃ i,t i∈C.1 i) ∨ signedSum s t∈C.2) :
    ∃ E N : Set ℝ, MeasurableSet E ∧ μ Eᶜ=0 ∧ MeasurableSet N ∧ ν N=0 ∧
      (AddSubgroup.closure E : Set ℝ)⊆N := by
  choose C hCfin hCme hCnull hCcov using h
  let Bad : Set ℝ := ⋃ (n : ℕ) (s : Fin n→Bool) (i : Fin n), (C n s).1 i
  let E := B\Bad
  let N : Set ℝ := {0} ∪ ⋃ (n : ℕ) (s : Fin n→Bool), (C n s).2
  have hBme : MeasurableSet Bad := MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun s =>
    MeasurableSet.iUnion fun i => (hCfin n s i).1
  have hBad : μ Bad=0 := measure_iUnion_null fun n => measure_iUnion_null fun s =>
    measure_iUnion_null fun i => (hCfin n s i).2
  refine ⟨E,N,hB.diff hBme,?_,?_,?_,?_⟩
  · have hh : Eᶜ=Bᶜ∪Bad := by
      ext x
      by_cases hx : x∈B <;> simp [E,hx]
    rw [hh]
    exact measure_union_null hBfull hBad
  · exact (MeasurableSet.singleton 0).union (MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun s => hCme n s)
  · exact measure_union_null hzero (measure_iUnion_null fun n =>
      measure_iUnion_null fun s => hCnull n s)
  · intro x hx
    have hx' := subgroupClosure_le_finite_signed E hx
    obtain ⟨n,s,t,ht,rfl⟩ := hx'
    rcases hCcov n s t (fun i => (ht i).1) with h'|h'
    · obtain ⟨i,hi⟩ := h'
      exact False.elim ((ht i).2 (mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨s,mem_iUnion.2 ⟨i,hi⟩⟩⟩))
    · exact Or.inr (mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨s,h'⟩⟩)

#print axioms summable_cylinder_covers_have_null_strips
#print axioms all_signed_sums_in_null_cover
end InvariantsUniversality.MeasureGeometry.OddsSubgroups

namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
open Set Filter MeasureTheory
open scoped Classical ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section NullStrips
variable {X : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  {I : Type*} [Fintype I]

set_option maxHeartbeats 1500000 in
theorem null_real_coordinate_strips
    (f : I→X→ℝ) (hf : ∀ i,Continuous (f i)) (μ : I→Measure ℝ)
    [∀ i,IsFiniteMeasure (μ i)] [∀ i,Measure.OuterRegular (μ i)]
    (hno : ∀ M : ℝ≥0,0<M →
      ¬∃ p : ProbabilityMeasure X,∀ i,Measure.map (f i) (p : Measure X)≤M • μ i) :
    ∃ C : I→Set ℝ,
      (∀ i,MeasurableSet (C i)) ∧ (∀ i,μ i (C i)=0) ∧ (∀ x,∃ i,f i x∈C i) := by
  let N : ℝ≥0 := Fintype.card I+1
  let M (n : ℕ) := N*2^n
  have hp (n : ℕ) : 0<M n := by dsimp [M,N]; positivity
  choose C hC hbudget hcover using fun n =>
    small_real_coordinate_strips f hf μ (M n) (hp n) (hno (M n) (hp n))
  refine summable_cylinder_covers_have_null_strips f μ (fun i n => C n i)
    (fun i n => hC n i) (fun i => ?_) hcover
  have h (n : ℕ) : μ i (C n i)≤(ENNReal.ofReal (1/2 : ℝ))^n := by
    have hb := ENNReal.ofReal_le_ofReal (hbudget n i)
    have hNp : 0 < (N : ℝ) := by dsimp [N]; positivity
    have hn : (Fintype.card I+1 : ℝ)/(M n : ℝ)=(1/2 : ℝ)^n := by
      change (Fintype.card I+1 : ℝ)/↑(N*2^n)=(1/2 : ℝ)^n
      simp only [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,N,NNReal.coe_add,
        NNReal.coe_natCast,NNReal.coe_one,div_pow,one_pow]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      ring
    rw [hn,ENNReal.ofReal_pow (by norm_num)] at hb
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le hb
  have ht := ENNReal.tsum_le_tsum h
  rw [ENNReal.tsum_geometric] at ht
  refine ne_of_lt (ht.trans_lt ?_)
  refine ENNReal.inv_lt_top.mpr ?_
  have hc : ENNReal.ofReal (1/2 : ℝ)<1 := by norm_num
  exact tsub_pos_of_lt hc

end NullStrips
#print axioms null_real_coordinate_strips
end InvariantsUniversality.MeasureGeometry.OddsSubgroups
open scoped Classical ENNReal
open MeasureTheory Set Function
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
set_option linter.style.haveILetI false

/-- A finite product law with its exact marginals, built using only the
stock binary product, not an extra Pi-measure cache. -/
theorem finite_product_probability {A : Type*} [MeasurableSpace A] (n : ℕ)
    (m : Fin n→Measure A) (hm : ∀ i,IsProbabilityMeasure (m i)) :
    ∃ p : Measure (Fin n→A),IsProbabilityMeasure p ∧
      ∀ i,p.map (fun x => x i)=m i := by
  induction n with
  | zero =>
    refine ⟨Measure.dirac Fin.elim0,inferInstance,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨q,hq,hmap⟩ := ih (fun i : Fin n => m i.succ) (fun i => hm i.succ)
    haveI : IsProbabilityMeasure (m 0) := hm 0
    haveI : IsProbabilityMeasure q := hq
    let extend (z : A×(Fin n→A)) : Fin (n+1)→A := Fin.cons (α := fun _ : Fin (n+1) => A) z.1 z.2
    have he : Measurable extend := measurable_pi_iff.2 (fun i => by
      induction i using Fin.cases with
      | zero =>
        change Measurable (fun z : A×(Fin n→A) => Fin.cons (α := fun _ : Fin (n+1) => A) z.1 z.2 0)
        simp only [Fin.cons_zero]
        exact measurable_fst
      | succ i =>
        change Measurable (fun z : A×(Fin n→A) => Fin.cons (α := fun _ : Fin (n+1) => A) z.1 z.2 i.succ)
        simp only [Fin.cons_succ]
        exact (measurable_pi_apply i).comp measurable_snd)
    let p := (Measure.prod (m 0) q).map extend
    have hp : IsProbabilityMeasure p := ⟨by rw [Measure.map_apply he MeasurableSet.univ]; simp⟩
    refine ⟨p,hp,fun i => ?_⟩
    induction i using Fin.cases with
    | zero =>
      change Measure.map (fun x : Fin (n+1)→A => x 0) ((m 0).prod q |>.map extend)=m 0
      rw [Measure.map_map (measurable_pi_apply 0) he]
      change ((m 0).prod q).map Prod.fst=m 0
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    | succ i =>
      change Measure.map (fun x : Fin (n+1)→A => x i.succ) ((m 0).prod q |>.map extend)=m i.succ
      rw [Measure.map_map (measurable_pi_apply i.succ) he]
      change ((m 0).prod q).map ((fun x : Fin n→A => x i) ∘ Prod.snd)=m i.succ
      rw [←Measure.map_map (measurable_pi_apply i) measurable_snd,Measure.map_snd_prod,
        measure_univ,one_smul,hmap]

/-- Complete a real finite tuple subprobability with equal marginal budgets.
This is only a mass completion, without requiring any support constraint
on the added law. The retained sublaw is unchanged. -/
theorem complete_finite_marginal_subprobability {A : Type*} [MeasurableSpace A] (n : ℕ)
    (l : Measure (Fin n→A)) [IsFiniteMeasure l] (hl : l univ<1)
    (m : Fin n→Measure A) (hm : ∀ i,IsProbabilityMeasure (m i))
    (h : ∀ i,l.map (fun x => x i)≤m i) :
    ∃ p : Measure (Fin n→A),IsProbabilityMeasure p ∧ l≤p ∧
      ∀ i,p.map (fun x => x i)=m i := by
  let r := 1-l univ
  have hr : r≠0 := (tsub_pos_of_lt hl).ne'
  have hr' : r≤1 := tsub_le_self
  have hrt : r≠∞ := ne_of_lt (hr'.trans_lt (by simp))
  let δ (i : Fin n) := m i-l.map (fun x => x i)
  have hδ (i : Fin n) : δ i univ=r := by
    haveI := hm i
    change (m i-l.map (fun x => x i)) univ=r
    rw [Measure.sub_apply MeasurableSet.univ (h i),measure_univ,
      Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ]
    rfl
  let q (i : Fin n) := r⁻¹ • δ i
  have hq (i : Fin n) : IsProbabilityMeasure (q i) := ⟨by
    change (r⁻¹ • δ i) univ=1
    rw [Measure.smul_apply,smul_eq_mul,hδ,ENNReal.inv_mul_cancel hr hrt]⟩
  obtain ⟨p,hp,hpmap⟩ := finite_product_probability n q hq
  haveI : IsProbabilityMeasure p := hp
  let P := r • p+l
  have hp' : IsProbabilityMeasure P := ⟨by
    change (r • p+l) univ=1
    rw [Measure.add_apply _ _ univ,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact tsub_add_cancel_of_le hl.le⟩
  refine ⟨P,hp',?_,fun i => ?_⟩
  · rw [Measure.le_iff]
    intro E _
    change l E≤(r • p+l) E
    rw [Measure.add_apply _ _ E]
    exact le_add_self
  change Measure.map (fun x : Fin n→A => x i) (r • p+l)=m i
  rw [Measure.map_add _ _ (measurable_pi_apply i),
    Measure.map_smul r (measurable_pi_apply i).aemeasurable,hpmap]
  change r • (r⁻¹ • δ i)+l.map (fun x => x i)=m i
  rw [smul_smul,
    ENNReal.mul_inv_cancel hr hrt,one_smul]
  exact Measure.sub_add_cancel_of_le (h i)

#print axioms finite_product_probability
#print axioms complete_finite_marginal_subprobability
end InvariantsUniversality.MeasureGeometry.OddsSubgroups
namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups
open Set Filter MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

def HasNonzeroACSignedCoupling (σ : Measure ℝ) : Prop :=
  ∃ (n : ℕ) (sg : Fin (n+1)→Bool) (p : Measure (Fin (n+1)→ℝ)),
    IsProbabilityMeasure p ∧ (∀ i,p.map (fun x => x i)=σ) ∧
    ∃ a : Measure ℝ,a≠0 ∧ a≪volume ∧ a≤p.map (signedSum sg)

theorem continuous_signedSum {n : ℕ} (s : Fin n→Bool) : Continuous (signedSum s) := by
  unfold signedSum
  apply continuous_finsetSum
  intro i _
  cases hs : s i
  · simp only [Bool.false_eq_true,ite_false]
    exact (continuous_apply i).neg
  · simpa only [hs,ite_true] using (continuous_apply i : Continuous (fun x : Fin n→ℝ => x i))

set_option maxHeartbeats 1800000 in
theorem cap_to_positive_ac_signed_coupling (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (B : ℝ) (n : ℕ) (sg : Fin (n+1)→Bool) (M : ℝ≥0) (hM : 0<M)
    (q : ProbabilityMeasure (Fin (n+1)→Icc (0:ℝ) B))
    (hp : ∀ i,Measure.map (fun x : Fin (n+1)→Icc (0:ℝ) B => (x i).val)
      (q : Measure _)≤M • σ)
    (hq : Measure.map (fun x : Fin (n+1)→Icc (0:ℝ) B => signedSum sg (fun i => (x i).val))
      (q : Measure _)≤M • volume) :
    HasNonzeroACSignedCoupling σ := by
  let read (x : Fin (n+1)→Icc (0:ℝ) B) : Fin (n+1)→ℝ := fun i => (x i).val
  have hr : Measurable read :=
    measurable_pi_iff.2 (fun i => measurable_subtype_coe.comp (measurable_pi_apply i))
  have hs := (continuous_signedSum sg).measurable
  let c₀ : ℝ := ((M : ℝ)+1)⁻¹
  let c := ENNReal.ofReal c₀
  have hM' : 0<(M : ℝ) := NNReal.coe_pos.2 hM
  have hc0 : 0<c₀ := by dsimp [c₀]; positivity
  have hc1 : c₀<1 := by
    dsimp [c₀]
    exact inv_lt_one_iff₀.2 (Or.inr (by linarith))
  have hc : 0<c := ENNReal.ofReal_pos.2 hc0
  have hc' : c<1 := by
    change ENNReal.ofReal c₀<1
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1) |>.2 hc1
  have hsc : c*(M : ℝ≥0∞)≤1 := by
    change ENNReal.ofReal c₀*(M : ℝ≥0∞)≤1
    rw [←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul hc0.le,←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    dsimp [c₀]
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  let l : Measure (Fin (n+1)→ℝ) := c • (q : Measure _).map read
  have hl : l univ=c := by
    rw [show l=c • (q : Measure _).map read from rfl,Measure.smul_apply,smul_eq_mul,
      Measure.map_apply hr MeasurableSet.univ,preimage_univ,measure_univ,mul_one]
  haveI : IsFiniteMeasure l := ⟨hl.trans_lt (hc'.trans (by simp))⟩
  have hlc {g : (Fin (n+1)→ℝ)→ℝ} (hg : Measurable g) {ν : Measure ℝ}
      (h : Measure.map (g ∘ read) (q : Measure _)≤M • ν) :
      l.map g≤ν := by
    change Measure.map g (c • (q : Measure _).map read)≤ν
    rw [Measure.map_smul c hg.aemeasurable,Measure.map_map hg hr]
    apply Measure.le_iff.2
    intro A _
    rw [Measure.smul_apply,smul_eq_mul]
    have hh : Measure.map (g ∘ read) (q : Measure _) A≤(M : ℝ≥0∞)*ν A := by
      have hA := h A
      rw [Measure.smul_apply] at hA
      exact hA
    calc
      _ ≤ c*((M : ℝ≥0∞)*ν A) := by gcongr
      _ = (c*(M : ℝ≥0∞))*ν A := (mul_assoc _ _ _).symm
      _ ≤ ν A := by
        convert (show (c * ↑M)*ν A ≤ 1*ν A by gcongr) using 1
        simp
  obtain ⟨p,hprob,hlp,hpm⟩ := complete_finite_marginal_subprobability (n+1) l (hl ▸ hc')
    (fun _ => σ) (fun _ => inferInstance) (fun i => hlc (measurable_pi_apply i) (hp i))
  let a := l.map (signedSum sg)
  have ha : a≤volume := hlc hs hq
  have hap : a≤p.map (signedSum sg) := Measure.map_mono hlp hs
  have han : a≠0 := by
    intro h
    have h0 := congrArg (fun m : Measure ℝ => m univ) h
    change l.map (signedSum sg) univ=0 at h0
    rw [Measure.map_apply hs MeasurableSet.univ,preimage_univ,hl] at h0
    exact hc.ne' h0
  exact ⟨n,sg,p,hprob,hpm,a,han,Measure.absolutelyContinuous_of_le ha,hap⟩

set_option maxHeartbeats 2000000 in
/-- Exact printed 12.4.4 (ii)→(iii). The AC part is represented by
a nonzero dominated positive law absolutely continuous with
respect to Lebesgue measure; the original marginals are exact. -/
theorem full_measure_groups_give_ac_signed_coupling
    (σ : Measure ℝ) [IsProbabilityMeasure σ] [Measure.OuterRegular σ]
    (B : ℝ) (hB : 0≤B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0)
    (hfull : ∀ E : Set ℝ,MeasurableSet E → σ Eᶜ=0 → AddSubgroup.closure E=⊤) :
    HasNonzeroACSignedCoupling σ := by
  by_contra hbad
  let ν : Measure ℝ := volume
  have h0 : ν ({0} : Set ℝ)=0 := measure_singleton 0
  have hc (n : ℕ) (sg : Fin n→Bool) :
      ∃ C : (Fin n→Set ℝ) × Set ℝ,
        (∀ i,MeasurableSet (C.1 i) ∧ σ (C.1 i)=0) ∧ MeasurableSet C.2 ∧ ν C.2=0 ∧
        ∀ t : Fin n→ℝ,(∀ i,t i∈Icc (0:ℝ) B) →
          (∃ i,t i∈C.1 i) ∨ signedSum sg t∈C.2 := by
    cases n with
    | zero =>
      refine ⟨(Fin.elim0,{0}),fun i => i.elim0,MeasurableSet.singleton _,h0,fun t _ => Or.inr ?_⟩
      simp [signedSum]
    | succ n =>
      let A := Icc (0:ℝ) B
      letI : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
      letI : Nonempty A := ⟨⟨0,le_rfl,hB⟩⟩
      let X := Fin (n+1)→A
      let paste (x : X) : Fin (n+1)→ℝ := fun i => (x i).val
      let F (i : Option (Fin (n+1))) (x : X) : ℝ :=
        i.elim (signedSum sg (paste x)) (fun j => (x j).val)
      have hF (i : Option (Fin (n+1))) : Continuous (F i) := by
        cases i with
        | none => exact (continuous_signedSum sg).comp (continuous_pi (fun i =>
            continuous_subtype_val.comp (continuous_apply i)))
        | some j => exact continuous_subtype_val.comp (continuous_apply j)
      let D := Icc (-((n+1)*B)) ((n+1)*B)
      let ν₀ : Measure ℝ := ν.restrict D
      let m (i : Option (Fin (n+1))) : Measure ℝ := i.elim ν₀ (fun _ => σ)
      letI : ∀ i,IsFiniteMeasure (m i) := fun i => by
        cases i with
        | none =>
          change IsFiniteMeasure (ν.restrict D)
          exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact isCompact_Icc.measure_lt_top⟩
        | some _ => exact inferInstanceAs (IsFiniteMeasure σ)
      letI : ∀ i,Measure.OuterRegular (m i) := fun i => by
        cases i <;> infer_instance
      obtain ⟨C,hC,hnull,hcov⟩ := null_real_coordinate_strips F hF m (fun M hM => by
        rintro ⟨q,hq⟩
        apply hbad
        apply cap_to_positive_ac_signed_coupling σ B n sg M hM q
        · intro i
          exact hq (some i)
        · refine (hq none).trans ?_
          apply Measure.le_iff.2
          intro A _
          simp only [Measure.smul_apply]
          change (M : ℝ≥0∞)*(ν.restrict D) A ≤ (M : ℝ≥0∞)*volume A
          exact mul_le_mul_right (Measure.restrict_le_self A) _)
      refine ⟨(fun i => C (some i),C none∩D),fun i => ⟨hC (some i),hnull (some i)⟩,
        (hC none).inter measurableSet_Icc,?_,fun t ht => ?_⟩
      · have h := hnull none
        change (ν.restrict D) (C none)=0 at h
        rwa [Measure.restrict_apply (hC none)] at h
      · let x : X := fun i => ⟨t i,ht i⟩
        obtain ⟨i,hi⟩ := hcov x
        cases i with
        | some i => exact Or.inl ⟨i,hi⟩
        | none =>
          refine Or.inr ⟨hi,?_⟩
          have hr (i : Fin (n+1)) : |if sg i then t i else -t i|≤B := by
            cases sg i <;> simp [abs_of_nonneg (ht i).1,(ht i).2]
          have hsum : |signedSum sg t|≤(n+1)*B := by
            unfold signedSum
            exact (Finset.abs_sum_le_sum_abs _ _).trans (by
              simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
                using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n+1)))) (fun i _ => hr i))
          exact abs_le.mp hsum
  obtain ⟨E,N,he,hσE,hN,hνN,hsub⟩ := all_signed_sums_in_null_cover σ ν (Icc (0:ℝ) B)
    measurableSet_Icc hσ h0 hc
  have H := hfull E he hσE
  rw [H] at hsub
  have hall : N=univ := Set.eq_univ_of_univ_subset hsub
  rw [hall] at hνN
  exact (by simp [ν] : ν univ≠0) hνN

#print axioms full_measure_groups_give_ac_signed_coupling
open Filter
open scoped Topology

theorem nonzero_ac_has_compact_density {a q : Measure ℝ} [IsFiniteMeasure a]
    (ha : a≠0) (hac : a≪volume) (hle : a≤q) :
    ∃ (K : Set ℝ) (c : ℝ≥0∞), IsCompact K ∧ volume K≠0 ∧ volume K≠∞ ∧
      c≠0 ∧ c≠∞ ∧ c • volume.restrict K≤q := by
  let f := a.rnDeriv volume
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have he : volume.withDensity f=a := Measure.withDensity_rnDeriv_eq _ _ hac
  have hp : 0 < ∫⁻ x,f x ∂(volume : Measure ℝ) := by
    rw [←Measure.restrict_univ (μ:=(volume : Measure ℝ)),←withDensity_apply _ MeasurableSet.univ,he]
    exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp ha)
  have hpos := (lintegral_pos_iff_support hf).1 hp
  let E (n : ℕ) : Set ℝ := {x | (↑(n+1) : ℝ≥0∞)⁻¹≤f x}∩Icc (-(n:ℝ)) n
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_le measurable_const hf).inter measurableSet_Icc
  have hEf (n : ℕ) : volume (E n)≠∞ :=
    ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_right : volume (E n)≤volume (Icc (-(n:ℝ)) n))
  have hcov : Function.support f⊆⋃ n,E n := by
    intro x hx
    have hx' : f x≠0 := hx
    obtain ⟨k,hk⟩ := ENNReal.exists_inv_nat_lt hx'
    obtain ⟨l,hl⟩ := exists_nat_gt |x|
    let n := k+l+1
    apply mem_iUnion.2
    refine ⟨n,?_⟩
    constructor
    · exact (ENNReal.inv_le_inv.mpr (by exact_mod_cast (show k≤n+1 by dsimp [n]; omega))).trans hk.le
    · have hln : (l:ℝ)≤n := by exact_mod_cast (show l≤n by dsimp [n]; omega)
      exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
  obtain ⟨n,hn⟩ : ∃ n, volume (E n)≠0 := by
    by_contra! H
    exact hpos.not_ge ((measure_mono hcov).trans_eq (measure_iUnion_null_iff.mpr H))
  obtain ⟨K,hKE,hK,hKp⟩ := (hE n).exists_lt_isCompact_of_ne_top (hEf n) (pos_iff_ne_zero.mpr hn)
  let c : ℝ≥0∞ := (↑(n+1))⁻¹
  have hc : c≠0 := by dsimp [c]; simp
  have hcf : c≠∞ := by dsimp [c]; simp
  refine ⟨K,c,hK,hKp.ne',ne_top_of_le_ne_top (hEf n) (measure_mono hKE),hc,hcf,?_⟩
  apply le_trans ?_ hle
  rw [←he]
  apply Measure.le_iff.2
  intro A hA
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA,withDensity_apply _ hA,
    ← setLIntegral_const (A∩K) c]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono_set inter_subset_left)
  filter_upwards [ae_restrict_mem (hA.inter hK.isClosed.measurableSet)] with x hx
  exact (hKE hx.2).1

theorem compact_subtract_overlap {K : Set ℝ} (hK : IsCompact K)
    (hp : volume K≠0) (hf : volume K≠∞) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, |t|<δ →
      volume K/2 ≤ volume (K∩(fun x : ℝ => x-t) ⁻¹' K) := by
  have hlt : volume K < volume K + volume K/2 := by
    simpa only [add_zero] using ENNReal.add_lt_add_left hf (ENNReal.div_pos hp (by simp) :
      (0:ℝ≥0∞)<volume K/2)
  obtain ⟨U,hKU,hU,hvol⟩ := K.exists_isOpen_lt_of_lt (volume K+volume K/2) hlt
  obtain ⟨δ,hδ,hct⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ,hδ,fun t ht => ?_⟩
  let L := (fun x : ℝ => x-t) ⁻¹' K
  have hm : MeasurableSet L :=
    (continuous_id.sub continuous_const).measurable hK.isClosed.measurableSet
  have hL : volume L=volume K := by
    dsimp only [L]
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-t)).measure_preimage
        hK.isClosed.measurableSet.nullMeasurableSet
  have hLU : L⊆U := by
    intro x hx
    apply hct
    apply Metric.mem_cthickening_of_dist_le x (x-t) δ K hx
    rw [Real.dist_eq,show x-(x-t)=t by ring]
    exact ht.le
  have hu : volume (K∪L)≤volume K+volume K/2 :=
    (measure_mono (union_subset hKU hLU)).trans hvol.le
  have hi := measure_union_add_inter (μ:=volume) K hm
  rw [hL] at hi
  change volume K/2≤volume (K∩L)
  by_contra! hh
  have hne : volume (K∪L)≠∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨hf,ENNReal.div_ne_top hf (by simp)⟩) hu
  have hc := ENNReal.add_lt_add_left hne hh
  rw [hi] at hc
  have hd : volume (K∪L)+volume K/2≤volume K+(volume K/2+volume K/2) := by
    rw [←add_assoc]
    gcongr
  rw [ENNReal.add_halves] at hd
  exact hc.not_ge hd

#print axioms nonzero_ac_has_compact_density
#print axioms compact_subtract_overlap

theorem shift_restricted_volume_le (K : Set ℝ) (hK : MeasurableSet K)
    (c : ℝ≥0∞) (t : ℝ) :
    c • volume.restrict (K∩(fun x : ℝ => x-t) ⁻¹' K) ≤
        (c • volume.restrict K).map (fun x : ℝ => x+t) := by
  have hadd := measurePreserving_add_right (volume : Measure ℝ) t
  rw [Measure.map_smul c hadd.measurable.aemeasurable]
  apply Measure.le_iff.2
  intro A hA
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.map_apply hadd.measurable hA,Measure.restrict_apply hA,
    Measure.restrict_apply (hadd.measurable hA)]
  apply mul_le_mul_right
  let L := (fun x : ℝ => x-t) ⁻¹' K
  have hL : MeasurableSet L := (continuous_id.sub continuous_const).measurable hK
  have hm := hadd.measure_preimage (hA.inter hL).nullMeasurableSet
  have he : ((fun x : ℝ => x+t) ⁻¹' (A∩L)) = ((fun x : ℝ => x+t) ⁻¹' A)∩K := by
    ext x
    simp [L]
  rw [he] at hm
  rw [hm]
  exact measure_mono (fun _ h => ⟨h.1,h.2.2⟩)

theorem glue_shifted_readout {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (p : Measure X) [IsFiniteMeasure p] (f g : X→ℝ) (hf : Measurable f) (hg : Measurable g)
    (r : Measure ℝ) (hrf : r≤p.map f) (hrg : r≤p.map g) :
    ∃ Q : Measure (X×X), ∃ _ : IsFiniteMeasure Q,
      Q.fst≤p ∧ Q.snd≤p ∧ r univ≤Q univ ∧ ∀ᵐ z ∂Q,f z.1=g z.2 := by
  let h (x : X) : ℝ×X := (g x,x)
  have hh : Measurable h := hg.prodMk measurable_id
  let L := p.map h
  haveI : IsFiniteMeasure L := isFiniteMeasure_of_le (p.map h) le_rfl
  have hLf : L.fst=p.map g := by
    rw [Measure.fst,show L=p.map h from rfl,Measure.map_map measurable_fst hh]
    rfl
  have hLs : L.snd=p := by
    rw [Measure.snd,show L=p.map h from rfl,Measure.map_map measurable_snd hh]
    exact Measure.map_id
  let j (z : X×X) : ℝ×X := (f z.1,z.2)
  have hj : Measurable j := (hf.comp measurable_fst).prodMk measurable_snd
  obtain ⟨Q,hQ,hQf,hQj,hQle⟩ :=
    InvariantsUniversality.Transport.SharpRepair.exists_transport_glue_step p hf L
  letI : IsFiniteMeasure Q := hQ
  have hQsf : (Q.map j).snd=Q.snd := by
    rw [Measure.snd,Measure.map_map measurable_snd hj]
    rfl
  have hQgj : (Q.map j).fst=(p.map f ⊓ L.fst) := by
    change (Q.map (fun z => (f z.1,z.2))).fst=_
    haveI : IsFiniteMeasure (p.map f ⊓ L.fst) :=
      isFiniteMeasure_of_le (p.map f) inf_le_left
    rw [hQj,Measure.fst_compProd]
  have hQmass : Q univ=(p.map f ⊓ L.fst) univ := by
    rw [←hQgj,Measure.fst_apply MeasurableSet.univ,preimage_univ,Measure.map_apply hj MeasurableSet.univ,preimage_univ]
  refine ⟨Q,hQ,hQf,?_,?_,?_⟩
  · rw [←hQsf,←hLs]
    exact Measure.map_mono hQle measurable_snd
  · rw [hQmass]
    exact (le_inf hrf (hLf ▸ hrg)) univ
  · have hm : MeasurableSet {z : ℝ×X | z.1=g z.2} := measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
    apply (ae_map_iff hj.aemeasurable hm).1
    apply hQle.absolutelyContinuous.ae_le
    apply (ae_map_iff hh.aemeasurable hm).2
    exact Filter.Eventually.of_forall fun _ => rfl

#print axioms shift_restricted_volume_le
#print axioms glue_shifted_readout

abbrev PhysicalSignedPath (n : ℕ) := Fin n → Bool×ℝ

def signedPathValue {n : ℕ} (x : PhysicalSignedPath n) : ℝ :=
  ∑ i, if (x i).1 then (x i).2 else -(x i).2

noncomputable def signedPathCounts {n : ℕ} (p : Measure (PhysicalSignedPath n)) : Measure ℝ :=
  ∑ i : Fin n,p.map (fun x => (x i).2)

theorem ac_signed_coupling_bounded_exact_paths (σ : Measure ℝ)
    (B : ℝ) (hB : 0≤B) (h : HasNonzeroACSignedCoupling σ) :
    ∃ M : ℝ≥0∞, M≠∞ ∧ ∀ w∈Icc (0:ℝ) B,
      ∃ (n : ℕ) (q : Measure (PhysicalSignedPath n)), IsProbabilityMeasure q ∧
        signedPathCounts q≤M • σ ∧ ∀ᵐ x ∂q,signedPathValue x=w := by
  classical
  obtain ⟨n,sg,p,hp,hm,a,han,hac,ha⟩ := h
  letI : IsProbabilityMeasure p := hp
  let f := signedSum sg
  have hf : Measurable f := (continuous_signedSum sg).measurable
  letI : IsFiniteMeasure a := isFiniteMeasure_of_le (p.map f) ha
  obtain ⟨K,c,hK,hKp,hKf,hcp,hcf,hden⟩ := nonzero_ac_has_compact_density han hac ha
  obtain ⟨δ,hδ,hov⟩ := compact_subtract_overlap hK hKp hKf
  obtain ⟨N,hN⟩ := exists_nat_gt (B/δ+1)
  have hN' : 0<(N:ℝ) := by linarith [div_nonneg hB hδ.le]
  have hDN : B<δ*(N:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).1 (by linarith)
  let m₀ := c*(volume K/2)
  have hm₀ : m₀≠0 := mul_ne_zero hcp (ENNReal.div_pos hKp (by simp)).ne'
  have hm₀f : m₀≠∞ := ENNReal.mul_ne_top hcf (ENNReal.div_ne_top hKf (by simp))
  let I := Fin N × (Bool × Fin (n+1))
  let k := Fintype.card I
  let e : I≃Fin k := Fintype.equivFin I
  let M : ℝ≥0∞ := (k:ℝ≥0∞)*m₀⁻¹
  refine ⟨M,ENNReal.mul_ne_top (by simp) (by simpa using hm₀),?_⟩
  intro w hw
  let t := w/(N:ℝ)
  have ht : |t|<δ := by
    dsimp [t]
    rw [abs_div,abs_of_nonneg hw.1,abs_of_pos hN']
    exact (div_lt_iff₀ hN').2 (hw.2.trans_lt hDN)
  let r := c • volume.restrict (K∩(fun x : ℝ => x-t) ⁻¹' K)
  have hr0 : m₀ ≤ r univ := by
    dsimp only [r,m₀]
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact mul_le_mul_right (hov t ht) c
  let F (x : Fin (n+1)→ℝ) := f x+t
  have hF : Measurable F := hf.add measurable_const
  have hrF : r≤p.map F := by
    have h1 := shift_restricted_volume_le K hK.isClosed.measurableSet c t
    have h2 := Measure.map_mono hden (measurable_id.add_const t)
    rw [Measure.map_map (measurable_id.add_const t) hf] at h2
    exact h1.trans h2
  have hrf : r≤p.map f := (Measure.restrict_mono (μ:=volume) (ν:=volume)
    inter_subset_left le_rfl |> fun H => by
      apply le_trans ?_ hden
      apply Measure.le_iff.2
      intro A _
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul_right (H A) c)
  obtain ⟨Q,hQ,hQleft,hQright,hmQ,hQae⟩ := glue_shifted_readout p F f hF hf r hrF hrf
  letI : IsFiniteMeasure Q := hQ
  let m := Q univ
  have hmm : m₀≤m := hr0.trans hmQ
  have hmp : m≠0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hm₀) hmm).ne'
  have hmf : m≠∞ := measure_ne_top Q _
  let decode (z : (Fin (n+1)→ℝ)×(Fin (n+1)→ℝ)) : PhysicalSignedPath k :=
    fun j => let u := e.symm j
      if u.2.1 then (sg u.2.2,z.2 u.2.2) else (!sg u.2.2,z.1 u.2.2)
  have hdec : Measurable decode := by
    apply measurable_pi_iff.2
    intro j
    dsimp [decode]
    split
    · exact measurable_const.prodMk ((measurable_pi_apply _).comp measurable_snd)
    · exact measurable_const.prodMk ((measurable_pi_apply _).comp measurable_fst)
  let q := (m⁻¹ • Q).map decode
  have hq : IsProbabilityMeasure q := ⟨by
    rw [show q=(m⁻¹ • Q).map decode from rfl,Measure.map_apply hdec MeasurableSet.univ,
      preimage_univ,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hmp hmf]⟩
  refine ⟨k,q,hq,?_,?_⟩
  · have hcols (j : Fin k) : q.map (fun x => (x j).2)≤m₀⁻¹ • σ := by
      have htarg : Measurable (fun x : PhysicalSignedPath k => (x j).2) :=
        measurable_snd.comp (measurable_pi_apply j)
      rw [show q=(m⁻¹ • Q).map decode from rfl,Measure.map_map htarg hdec,
        Measure.map_smul _ (htarg.comp hdec).aemeasurable]
      have hh : Q.map ((fun x : PhysicalSignedPath k => (x j).2) ∘ decode)≤σ := by
        let u := e.symm j
        change Q.map (fun z => (if u.2.1 then (sg u.2.2,z.2 u.2.2) else
          (!sg u.2.2,z.1 u.2.2)).2)≤σ
        cases hu : u.2.1
        · simp only [Bool.false_eq_true,ite_false]
          change Q.map ((fun x => x u.2.2) ∘ Prod.fst)≤σ
          rw [←Measure.map_map (measurable_pi_apply u.2.2) measurable_fst]
          exact (Measure.map_mono hQleft (measurable_pi_apply _)).trans_eq (hm _)
        · simp only [ite_true]
          change Q.map ((fun x => x u.2.2) ∘ Prod.snd)≤σ
          rw [←Measure.map_map (measurable_pi_apply u.2.2) measurable_snd]
          exact (Measure.map_mono hQright (measurable_pi_apply _)).trans_eq (hm _)
      apply Measure.le_iff.2
      intro A _
      rw [Measure.smul_apply,smul_eq_mul,Measure.smul_apply,smul_eq_mul]
      exact (mul_le_mul_right (hh A) _).trans (mul_le_mul_left (ENNReal.inv_le_inv.mpr hmm) _)
    unfold signedPathCounts
    calc
      _ ≤ ∑ _ : Fin k,m₀⁻¹ • σ := Finset.sum_le_sum (fun j _ => hcols j)
      _ = M • σ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℝ≥0∞,smul_smul]
  · have hv : Measurable (@signedPathValue k) := by
      unfold signedPathValue
      apply Finset.measurable_sum
      intro i _
      exact Measurable.ite ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton true))
        (measurable_snd.comp (measurable_pi_apply i))
        (measurable_snd.comp (measurable_pi_apply i)).neg
    apply (ae_map_iff hdec.aemeasurable (measurableSet_eq_fun hv measurable_const)).2
    apply ((Measure.AbsolutelyContinuous.rfl : Q≪Q).smul_left m⁻¹).ae_le
    filter_upwards [hQae] with z hz
    have hh : signedPathValue (decode z)=(N:ℝ)*(f z.2-f z.1) := by
      unfold signedPathValue
      rw [←Fintype.sum_equiv e
        (fun u : I => if ((decode z) (e u)).1 then ((decode z) (e u)).2 else -((decode z) (e u)).2) _
        (fun _ => rfl)]
      simp only [decode,Equiv.symm_apply_apply,I,Fintype.sum_prod_type]
      have hh' (b : Bool) :
          (∑ j : Fin (n+1), if (if b then (sg j,z.2 j) else (!sg j,z.1 j)).1
            then (if b then (sg j,z.2 j) else (!sg j,z.1 j)).2
            else -(if b then (sg j,z.2 j) else (!sg j,z.1 j)).2) =
              (if b then f z.2 else -(f z.1)) := by
        cases b
        · simp only [Bool.false_eq_true,ite_false,f,signedSum]
          rw [←Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          cases sg j <;> simp
        · rfl
      simp only [hh',Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false]
      simp [sub_eq_add_neg]
      ring
    rw [hh]
    change f z.1+t=f z.2 at hz
    rw [←hz]
    have hdiff : f z.1+t-f z.1=t := by ring
    rw [hdiff]
    exact mul_div_cancel₀ w hN'.ne'
#print axioms ac_signed_coupling_bounded_exact_paths

abbrev OddsTape (B : ℝ) := (ℕ→Bool) × (ℕ→Bool × Icc (0:ℝ) B)

def odActive {B : ℝ} (j : ℕ) : Set (OddsTape B) :=
  {p | ∀ i≤j, p.1 i=false}

def odStop {B : ℝ} (n : ℕ) : Set (OddsTape B) :=
  {p | (∀ i<n,p.1 i=false) ∧ p.1 n=true}

def odSize {B : ℝ} (j : ℕ) (p : OddsTape B) : ℝ := (p.2 j).2.val

def odValue {B : ℝ} (n : ℕ) (p : OddsTape B) : ℝ :=
  ∑ i ∈ Finset.range n, if (p.2 i).1 then odSize i p else -(odSize i p)

theorem isClopen_odActive (B : ℝ) (j : ℕ) : IsClopen (@odActive B j) := by
  have h : @odActive B j = ⋂ i∈Finset.range (j+1),
      (fun p : OddsTape B => p.1 i) ⁻¹' ({false} : Set Bool) := by
    ext x
    simp [odActive]
  rw [h]
  exact (Finset.finite_toSet _).isClopen_biInter (fun i _ =>
    (isClopen_discrete ({false} : Set Bool)).preimage ((continuous_apply i).comp continuous_fst))

theorem isClopen_odStop (B : ℝ) (j : ℕ) : IsClopen (@odStop B j) := by
  have h : @odStop B j = (⋂ i∈Finset.range j,
      (fun p : OddsTape B => p.1 i) ⁻¹' ({false} : Set Bool)) ∩
      (fun p : OddsTape B => p.1 j) ⁻¹' ({true} : Set Bool) := by
    ext x
    simp [odStop]
  rw [h]
  exact ((Finset.finite_toSet _).isClopen_biInter (fun i _ =>
    (isClopen_discrete ({false} : Set Bool)).preimage <| (continuous_apply i).comp continuous_fst)).inter
      ((isClopen_discrete ({true} : Set Bool)).preimage <| (continuous_apply j).comp continuous_fst)

theorem continuous_odSize (B : ℝ) (j : ℕ) : Continuous (@odSize B j) :=
  continuous_subtype_val.comp (continuous_snd.comp ((continuous_apply j).comp continuous_snd))

theorem continuous_odValue (B : ℝ) (n : ℕ) : Continuous (@odValue B n) := by
  unfold odValue
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun b : Bool => if b then (1:ℝ) else -1) := continuous_of_discreteTopology
  have hh := (h.comp (continuous_fst.comp ((continuous_apply i).comp continuous_snd))).mul
    (continuous_odSize B i)
  convert hh using 1
  funext p
  cases hsign : (p.2 i).1 <;> simp [hsign,Function.comp_def,Pi.mul_apply]

theorem lowerSemicontinuous_prob_eval {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {U : Set X} (hU : IsOpen U) :
    LowerSemicontinuous (fun p : ProbabilityMeasure X => (p : Measure X) U) :=
  lowerSemicontinuous_iff_le_liminf.mpr (fun _ =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hU)

noncomputable def tapeCounts {B : ℝ} (p : Measure (OddsTape B)) : Measure ℝ :=
  Measure.sum fun j => (p.restrict (odActive j)).map (odSize j)

theorem tapeCounts_apply {B : ℝ} (p : Measure (OddsTape B)) {A : Set ℝ} (hA : MeasurableSet A) :
    tapeCounts p A=∑' j,p (odSize j ⁻¹' A ∩ odActive j) := by
  rw [tapeCounts,Measure.sum_apply _ hA]
  refine tsum_congr fun _ => ?_
  rw [Measure.map_apply (continuous_odSize _ _).measurable hA,
    Measure.restrict_apply ((continuous_odSize _ _).measurable hA)]

theorem compact_tape_budget_closed (B : ℝ) (α : Measure ℝ) [Measure.OuterRegular α] :
    IsClosed {p : ProbabilityMeasure (OddsTape B) | tapeCounts (p : Measure (OddsTape B))≤α} := by
  have he : {p : ProbabilityMeasure (OddsTape B) | tapeCounts (p : Measure (OddsTape B))≤α} =
      ⋂ (U : Set ℝ) (_ : IsOpen U) (F : Finset ℕ),
        {p : ProbabilityMeasure (OddsTape B) |
          ∑ j ∈ F,(p : Measure (OddsTape B)) (odSize j ⁻¹' U ∩ odActive j)≤α U} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro hp U hU F
      apply le_trans ?_ (hp U)
      rw [tapeCounts_apply _ hU.measurableSet,ENNReal.tsum_eq_iSup_sum]
      exact le_iSup (fun F : Finset ℕ => ∑ j∈F,(p : Measure (OddsTape B)) (odSize j ⁻¹' U ∩ odActive j)) F
    · intro hp
      apply Measure.le_iff.2
      intro A hA
      apply le_of_forall_gt
      intro r hr
      obtain ⟨U,hAU,hU,hUr⟩ := A.exists_isOpen_lt_of_lt r hr
      apply lt_of_le_of_lt (le_trans (measure_mono hAU) ?_) hUr
      rw [tapeCounts_apply _ hU.measurableSet,ENNReal.tsum_eq_iSup_sum]
      exact iSup_le (hp U hU)
  rw [he]
  apply isClosed_iInter; intro U
  apply isClosed_iInter; intro hU
  apply isClosed_iInter; intro F
  have h :
      LowerSemicontinuous (fun p : ProbabilityMeasure (OddsTape B) =>
        ∑ j ∈ F,(p : Measure (OddsTape B)) (odSize j ⁻¹' U ∩ odActive j)) := by
    classical
    induction F using Finset.induction_on with
    | empty => simpa using (lowerSemicontinuous_const :
        LowerSemicontinuous (fun _ : ProbabilityMeasure (OddsTape B) => (0:ℝ≥0∞)))
    | insert a F ha hi =>
        simp only [Finset.sum_insert ha]
        exact (lowerSemicontinuous_prob_eval ((hU.preimage (continuous_odSize _ _)).inter
          (isClopen_odActive _ _).isOpen)).add hi
  exact h.isClosed_preimage (α U)

#print axioms compact_tape_budget_closed

theorem odStop_unique {B : ℝ} {n m : ℕ} {p : OddsTape B}
    (hn : p∈odStop n) (hm : p∈odStop m) : n=m := by
  rcases lt_trichotomy n m with hl|he|hg
  · exact Bool.noConfusion (hn.2.symm.trans (hm.1 _ hl))
  · exact he
  · exact Bool.noConfusion (hm.2.symm.trans (hn.1 _ hg))

theorem odStop_or_infinite {B : ℝ} (p : OddsTape B) :
    (∃ n, p∈odStop n) ∨ p∈⋂ j,odActive j := by
  classical
  by_cases h : ∃ i,p.1 i=true
  · exact Or.inl ⟨Nat.find h,fun i hi => Bool.eq_false_iff.mpr (Nat.find_min h hi),Nat.find_spec h⟩
  · exact Or.inr (mem_iInter.mpr fun j i _ => Bool.eq_false_iff.mpr fun hi => h ⟨i,hi⟩)

theorem any_finite_count_budget_stops {B : ℝ} {p : Measure (OddsTape B)}
    (h : tapeCounts p univ≠∞) : ∀ᵐ x ∂p, ∃ n, x∈odStop n := by
  have he : {x : OddsTape B | ¬∃ n,x∈odStop n} = ⋂ j,odActive j := by
    ext x
    constructor
    · exact fun hx => (odStop_or_infinite x).resolve_left hx
    · intro hx hn
      obtain ⟨n,hn⟩ := hn
      exact Bool.noConfusion (hn.2.symm.trans ((mem_iInter.1 hx n) n le_rfl))
  rw [ae_iff,he]
  by_contra hn
  apply h
  rw [tapeCounts_apply p MeasurableSet.univ]
  simp only [preimage_univ,univ_inter]
  apply top_unique
  calc
    ⊤ = ∑' _ : ℕ,p (⋂ j,odActive j) := (ENNReal.tsum_const_eq_top_of_ne_zero hn).symm
    _ ≤ _ := ENNReal.tsum_le_tsum (fun j => measure_mono (iInter_subset _ j))

noncomputable def odSum {B : ℝ} (p : OddsTape B) : ℝ :=
  if h : ∃ n,p∈odStop n then odValue (Nat.find h) p else 0

theorem odSum_eq {B : ℝ} {p : OddsTape B} {n : ℕ} (hp : p∈odStop n) : odSum p=odValue n p := by
  unfold odSum
  rw [dite_eq_left ⟨n,hp⟩]
  congr 1
  exact odStop_unique (Nat.find_spec (show ∃ m,p∈odStop m from ⟨n,hp⟩)) hp

theorem measurable_odSum (B : ℝ) : Measurable (@odSum B) := by
  classical
  intro A hA
  have hclose : @odSum B ⁻¹' A = (⋃ n, odStop n ∩ odValue n ⁻¹' A) ∪
      if 0∈A then (⋃ n : ℕ, @odStop B n)ᶜ else ∅ := by
    ext p
    by_cases h : ∃ n, p∈odStop n
    · obtain ⟨n,hn⟩ := h
      rw [mem_preimage,odSum_eq hn]
      constructor
      · exact fun hw => Or.inl (mem_iUnion.mpr ⟨n,hn,hw⟩)
      · intro hp
        rcases hp with hp|hp
        · obtain ⟨i,hi,hv⟩ := mem_iUnion.mp hp
          rwa [odStop_unique hi hn] at hv
        · split at hp
          · exact (hp (mem_iUnion.mpr ⟨n,hn⟩)).elim
          · exact hp.elim
    · have hh : p∉⋃ n, @odStop B n := mt mem_iUnion.1 h
      rw [mem_preimage,show odSum p=0 from dite_eq_right h]
      have hh' : p∉⋃ n, @odStop B n∩odValue n ⁻¹' A :=
        mt (fun hp => mem_iUnion.mpr ((mem_iUnion.mp hp).imp (fun _ h => h.1))) hh
      by_cases hz : 0∈A
      · simpa only [hz,ite_true,mem_union,not_or,hh',false_or,mem_compl_iff,true_iff] using hh
      · simp only [hz,ite_false,mem_union,hh',mem_empty_iff_false,or_self]
  rw [hclose]
  apply MeasurableSet.union
  · exact MeasurableSet.iUnion fun n =>
      (isClopen_odStop B n).isOpen.measurableSet.inter ((continuous_odValue B n).measurable hA)
  · split
    · exact (MeasurableSet.iUnion fun n => (isClopen_odStop B n).isOpen.measurableSet).compl
    · exact MeasurableSet.empty

noncomputable def tapeError {B : ℝ} (w : ℝ) (p : Measure (OddsTape B)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (abs (w-odSum x)) ∂p

def odMistake {B : ℝ} (w d : ℝ) (n : ℕ) : Set (OddsTape B) :=
  odStop n ∩ {x | d < (abs (w-odValue n x))}

theorem isOpen_odMistake (B w d : ℝ) (n : ℕ) : IsOpen (@odMistake B w d n) :=
  (isClopen_odStop B n).isOpen.inter (isOpen_lt continuous_const
    (continuous_const.sub (continuous_odValue B n)).abs)

theorem tape_error_dominates_open {B : ℝ} (w d : ℝ) (n : ℕ) (p : Measure (OddsTape B)) :
    ENNReal.ofReal d * p (odMistake w d n) ≤ tapeError w p := by
  have hD := (isOpen_odMistake B w d n).measurableSet
  rw [←setLIntegral_const (odMistake w d n) (ENNReal.ofReal d)]
  unfold tapeError
  have hh : (∫⁻ x, ENNReal.ofReal (abs (w-odSum x)) ∂(p.restrict (odMistake w d n))) ≤
      ∫⁻ x, ENNReal.ofReal (abs (w-odSum x)) ∂p :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  apply le_trans ?_ hh
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  exact ENNReal.ofReal_le_ofReal ((show d<(abs (w-odValue n x)) from hx.2).le.trans_eq
    (by rw [odSum_eq hx.1]))

set_option maxHeartbeats 1000000 in
theorem exact_tape_of_approx {B w : ℝ} (α : Measure ℝ) [Measure.OuterRegular α]
    (h : ∀ ε : ℝ≥0∞, 0<ε →
      ∃ p : ProbabilityMeasure (OddsTape B), tapeCounts (p:Measure (OddsTape B))≤α ∧
        tapeError w (p:Measure (OddsTape B))<ε) :
    ∃ p : ProbabilityMeasure (OddsTape B), tapeCounts (p:Measure (OddsTape B))≤α ∧
      ∀ n, (p:Measure (OddsTape B)) (odStop n ∩ {x | odValue n x ≠ w})=0 := by
  classical
  let S := {p : ProbabilityMeasure (OddsTape B) | tapeCounts (p:Measure (OddsTape B))≤α}
  let I := ℕ × ({d : ℝ // 0<d} × {ε : ℝ≥0∞ // 0<ε})
  let T (a : I) := {p : ProbabilityMeasure (OddsTape B) |
    (p:Measure (OddsTape B)) (odMistake w a.2.1.val a.1)≤a.2.2.val}
  have hc : IsCompact S := (compact_tape_budget_closed B α).isCompact
  have htc (a : I) : IsClosed (T a) :=
    (lowerSemicontinuous_prob_eval (isOpen_odMistake B w a.2.1.val a.1)).isClosed_preimage _
  obtain ⟨p,hp,hq⟩ := hc.inter_iInter_nonempty T htc
    (fun J => by
      let budget (a : I) : ℝ≥0∞ := ENNReal.ofReal a.2.1.val*a.2.2.val
      let e := J.inf budget
      have he : 0<e := by
        dsimp [e]
        rw [Finset.lt_inf_iff]
        · exact fun a _ => pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.ofReal_pos.2 a.2.1.property).ne' a.2.2.property.ne')
        · simp
      obtain ⟨q,hq,herr⟩ := h e he
      refine ⟨q,hq,mem_iInter.2 fun j => mem_iInter.2 fun hj => ?_⟩
      have hd := tape_error_dominates_open w j.2.1.val j.1 (q:Measure (OddsTape B))
      have hb : tapeError w (q:Measure (OddsTape B))<budget j :=
        herr.trans_le (Finset.inf_le hj)
      have hc' := hd.trans hb.le
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 j.2.1.property).ne'
        ENNReal.ofReal_ne_top).1 hc')
  refine ⟨p,hp,?_⟩
  intro n
  have hz (d : ℝ) (hd : 0<d) : (p:Measure (OddsTape B)) (odMistake w d n)=0 := by
    apply le_antisymm ?_ zero_le
    apply le_of_forall_gt
    intro ε hε
    obtain ⟨u,hu,hue⟩ := exists_between hε
    exact lt_of_le_of_lt (mem_iInter.1 hq (n,⟨d,hd⟩,⟨u,hu⟩)) hue
  have hcoverN : odStop n ∩ {x : OddsTape B | odValue n x ≠ w} =
      ⋃ j : ℕ, odMistake w (1/((j:ℝ)+1)) n := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      have ha : 0 < abs (w-odValue n x) := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx.2))
      obtain ⟨j,hj⟩ := exists_nat_gt (1/abs (w-odValue n x))
      refine ⟨j,hx.1,?_⟩
      change 1/((j:ℝ)+1)<abs (w-odValue n x)
      apply (div_lt_iff₀ (by positivity)).2
      have he := (div_lt_iff₀ ha).1 hj
      rw [mul_add,mul_one]
      linarith
    · rintro ⟨j,hst,hv⟩
      refine ⟨hst,?_⟩
      intro H
      change odValue n x=w at H
      change 1/((j:ℝ)+1)<abs (w-odValue n x) at hv
      rw [H,sub_self,abs_zero] at hv
      exact hv.not_ge (by positivity)
  rw [hcoverN]
  exact measure_iUnion_null_iff.mpr fun j => hz _ (by positivity)

#print axioms exact_tape_of_approx

theorem exact_tape_hit_all_full_sets (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {M : ℝ≥0∞} (hM : M≠∞) {b w : ℝ} (E : Set ℝ) (hE : MeasurableSet E) (hEc : σ Eᶜ=0)
    (p : ProbabilityMeasure (OddsTape b))
    (hcnt : tapeCounts (p:Measure (OddsTape b))≤M • σ)
    (hex : ∀ n, (p:Measure (OddsTape b)) (odStop n∩{x | odValue n x≠w})=0) :
    w ∈ AddSubgroup.closure E := by
  let μ := (p:Measure (OddsTape b))
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (p:Measure (OddsTape b)))
  have hInf : tapeCounts μ univ ≠∞ := by
    apply ne_top_of_le_ne_top _ (hcnt univ)
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact hM
  have hgood : ∀ᵐ x ∂μ, ∀ n, x∈odStop n → odValue n x=w := by
    apply ae_all_iff.2
    intro n
    rw [ae_iff]
    push Not
    exact hex n
  have hstep : ∀ᵐ x ∂μ, ∀ j, x∈odActive j → odSize j x∈E := by
    apply ae_all_iff.2
    intro j
    rw [ae_iff]
    push Not
    have hh : μ (odSize j ⁻¹' Eᶜ ∩ odActive j)≤tapeCounts μ Eᶜ := by
      rw [tapeCounts_apply μ hE.compl,ENNReal.tsum_eq_iSup_sum]
      simpa using (le_iSup (fun F : Finset ℕ => ∑ j ∈ F, μ (odSize j ⁻¹' Eᶜ ∩ odActive j)) {j})
    have hzero : tapeCounts μ Eᶜ=0 :=
      le_antisymm ((hcnt Eᶜ).trans_eq (by rw [Measure.smul_apply,smul_eq_mul,hEc,mul_zero])) zero_le
    have he : {x : OddsTape b | x∈odActive j ∧ odSize j x∉E} =
        odSize j ⁻¹' Eᶜ∩odActive j := by
      ext x
      simp [and_comm]
    rw [he]
    exact le_antisymm (hh.trans_eq hzero) zero_le
  obtain ⟨x,hx,hs,hv⟩ := (show ∀ᵐ x ∂μ, (∃ n,x∈odStop n) ∧
      (∀ j,x∈odActive j → odSize j x∈E) ∧ (∀ n,x∈odStop n → odValue n x=w) from
      (any_finite_count_budget_stops hInf).and (hstep.and hgood)).exists
  obtain ⟨n,hn⟩ := hx
  rw [←hv n hn]
  apply (AddSubgroup.closure E).sum_mem
  intro j hj
  have hj' := Finset.mem_range.1 hj
  have hE := AddSubgroup.subset_closure (hs j (fun i hi => hn.1 i (hi.trans_lt hj')))
  split
  · exact hE
  · exact (AddSubgroup.closure E).neg_mem hE

theorem subgroup_eq_top_of_contains_interval {G : AddSubgroup ℝ} {b : ℝ} (hb : 0<b)
    (h : Icc (0:ℝ) b⊆G) : G=⊤ := by
  have H (x : ℝ) (hx : 0≤x) : x∈G := by
    obtain ⟨n,hn⟩ := exists_nat_gt (x/b)
    have hp : 0<(n:ℝ) := (div_nonneg hx hb.le).trans_lt hn
    have hm : x/(n:ℝ)∈G := h ⟨div_nonneg hx hp.le,(div_le_iff₀ hp).2 (by
      rw [mul_comm]
      exact ((div_lt_iff₀ hb).1 hn).le)⟩
    have hh := G.nsmul_mem hm n
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hp.ne'] at hh
    exact hh
  apply top_unique
  intro x _
  by_cases hx : 0≤x
  · exact H x hx
  · simpa using G.neg_mem (H (-x) (by linarith))

#print axioms exact_tape_hit_all_full_sets
#print axioms subgroup_eq_top_of_contains_interval

theorem finite_path_maps_to_exact_tape (σ : Measure ℝ) {B : ℝ} (hB : 0≤B)
    (hσ : σ (Icc 0 B)ᶜ=0) {n : ℕ} (q : Measure (PhysicalSignedPath n))
    [IsProbabilityMeasure q] {M : ℝ≥0∞} (hM : signedPathCounts q≤M • σ)
    {w : ℝ} (hw : ∀ᵐ x ∂q,signedPathValue x=w) :
    ∃ p : ProbabilityMeasure (OddsTape B), tapeCounts (p:Measure (OddsTape B))≤M • σ ∧
      tapeError w (p:Measure (OddsTape B))=0 := by
  classical
  let z₀ : Icc (0:ℝ) B := ⟨0,le_rfl,hB⟩
  let clip (x : ℝ) : Icc (0:ℝ) B := ⟨max 0 (min x B),le_max_left _ _,
    max_le hB (min_le_right _ _)⟩
  have hcl : Measurable clip :=
    (continuous_const.max (continuous_id.min continuous_const)).measurable.subtype_mk
  let lift (x : PhysicalSignedPath n) : OddsTape B :=
    (fun j => decide (j=n), fun j => if h : j<n then ((x ⟨j,h⟩).1,clip (x ⟨j,h⟩).2) else (false,z₀))
  have hl : Measurable lift := by
    apply measurable_const.prodMk
    apply measurable_pi_iff.2
    intro i
    split
    · exact (measurable_fst.comp (measurable_pi_apply _)).prodMk
        (hcl.comp (measurable_snd.comp (measurable_pi_apply _)))
    · exact measurable_const
  have hae : ∀ᵐ x ∂q,∀ j : Fin n,(x j).2∈Icc (0:ℝ) B := by
    apply ae_all_iff.2
    intro j
    let read (x : PhysicalSignedPath n) := (x j).2
    have hr : Measurable read := measurable_snd.comp (measurable_pi_apply j)
    have hqj : q.map read≤signedPathCounts q := by
      unfold signedPathCounts
      apply Measure.le_iff.2
      intro A _
      rw [Measure.finsetSum_apply]
      exact Finset.single_le_sum (f:=fun i : Fin n => (q.map (fun x => (x i).2)) A)
        (fun _ _ => zero_le) (Finset.mem_univ j)
    apply (ae_map_iff hr.aemeasurable measurableSet_Icc).1
    rw [ae_iff]
    change q.map read (Icc (0:ℝ) B)ᶜ=0
    exact le_antisymm (((hqj.trans hM) _).trans_eq
      (by rw [Measure.smul_apply,smul_eq_mul,hσ,mul_zero])) zero_le
  have hs (x : PhysicalSignedPath n) : lift x∈odStop n := by
    constructor
    · intro i hi
      simp [lift,hi.ne]
    · simp [lift]
  have hact (x : PhysicalSignedPath n) (j : ℕ) :
      lift x∈odActive j ↔ j<n := by
    constructor
    · intro h
      by_contra! hj
      have hh := h n hj
      simp [lift] at hh
    · intro hj i hi
      simp [lift,(hi.trans_lt hj).ne]
  let P : ProbabilityMeasure (OddsTape B) := ⟨q.map lift,⟨by
    rw [Measure.map_apply hl MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩
  have hsize {j : ℕ} (hj : j<n) :
      (fun x => odSize j (lift x)) =ᵐ[q] (fun x => (x ⟨j,hj⟩).2) := by
    filter_upwards [hae] with x hx
    have h := hx ⟨j,hj⟩
    simp [odSize,lift,hj,clip,min_eq_left h.2,max_eq_right h.1]
  have hC : tapeCounts (P:Measure (OddsTape B))=signedPathCounts q := by
    ext1 A hA
    rw [tapeCounts_apply _ hA,signedPathCounts,Measure.finsetSum_apply,
      Finset.sum_fin_eq_sum_range,tsum_eq_sum (s:=Finset.range n)]
    · apply Finset.sum_congr rfl
      intro j hj
      have hn := Finset.mem_range.1 hj
      simp only [dite_eq_left hn]
      have hm := ((continuous_odSize B j).measurable hA).inter (isClopen_odActive B j).isOpen.measurableSet
      change q.map lift (odSize j ⁻¹' A ∩ odActive j)=_
      rw [Measure.map_apply hl hm]
      have he : lift ⁻¹' (odSize j ⁻¹' A∩odActive j) =
          (fun x => odSize j (lift x)) ⁻¹' A := by
        ext x
        simp [hact,hn]
      rw [he]
      have hm' : Measurable (fun x => odSize j (lift x)) := (continuous_odSize B j).measurable.comp hl
      rw [←Measure.map_apply hm' hA,Measure.map_congr (hsize hn)]
    · intro j hj
      have hn : ¬j<n := mt Finset.mem_range.2 hj
      have hm := ((continuous_odSize B j).measurable hA).inter (isClopen_odActive B j).isOpen.measurableSet
      change q.map lift (odSize j ⁻¹' A∩odActive j)=0
      rw [Measure.map_apply hl hm,show lift ⁻¹' (odSize j ⁻¹' A∩odActive j)=∅ by
        ext x; simp [hact,hn],measure_empty]
  refine ⟨P,by rw [hC]; exact hM,?_⟩
  have hsum : ∀ᵐ x ∂q,odSum (lift x)=w := by
    filter_upwards [hae,hw] with x hx h
    rw [odSum_eq (hs x),←h]
    unfold odValue signedPathValue
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hn := Finset.mem_range.1 hj
    have hC' := hx ⟨j,hn⟩
    simp [lift,odSize,hn,clip,min_eq_left hC'.2,max_eq_right hC'.1]
  have ha : ∀ᵐ x ∂(P:Measure (OddsTape B)), odSum x=w :=
    (ae_map_iff hl.aemeasurable (measurableSet_eq_fun (measurable_odSum B) measurable_const)).2 hsum
  unfold tapeError
  apply (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (measurable_const.sub (measurable_odSum B)))).aemeasurable).2
  filter_upwards [ha] with x hx
  simp [hx]

#print axioms finite_path_maps_to_exact_tape

noncomputable def oddsStepScore (σ : Measure ℝ) (B w : ℝ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (p : ProbabilityMeasure (OddsTape B)) (m : ℝ≥0∞),
    tapeCounts (p:Measure (OddsTape B))≤m • σ ∧ r=tapeError w (p:Measure (OddsTape B))+z*m}

noncomputable def distributedOddsRate (σ : Measure ℝ) (B : ℝ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ w : Icc (0:ℝ) B,oddsStepScore σ B w.val z

def HasLinearDistributedOddsRate (σ : Measure ℝ) (B : ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C≠∞ ∧ ∃ δ : ℝ≥0∞, 0<δ ∧ ∀ z : ℝ≥0∞,
    0<z → z<δ → distributedOddsRate σ B z≤C*z

theorem linear_odds_rate_has_bounded_approximate_paths (σ : Measure ℝ) {B : ℝ}
    (h : HasLinearDistributedOddsRate σ B) :
    ∃ C : ℝ≥0∞, C≠∞ ∧ ∀ w∈Icc (0:ℝ) B,∀ ε : ℝ≥0∞, 0<ε →
      ∃ p : ProbabilityMeasure (OddsTape B), tapeCounts (p:Measure (OddsTape B))≤C • σ ∧
        tapeError w (p:Measure (OddsTape B))<ε := by
  obtain ⟨C,hC,δ,hδ,H⟩ := h
  let c := C+1
  have hc : c≠∞ := ENNReal.add_ne_top.mpr ⟨hC,by simp⟩
  have hCc : C<c := by
    dsimp [c]
    simpa only [add_zero] using ENNReal.add_lt_add_left hC (zero_lt_one : (0:ℝ≥0∞)<1)
  refine ⟨c,hc,?_⟩
  intro w hw ε hε
  have hmin : 0<min (min δ 1) (ε/c) := lt_min (lt_min hδ zero_lt_one) (ENNReal.div_pos hε.ne' hc)
  obtain ⟨z,hzp,hz⟩ := exists_between hmin
  have hzδ : z<δ := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hzf : z≠∞ := (hz.trans_le ((min_le_left _ _).trans (min_le_right _ _))).ne_top
  have hzε : z*c≤ε :=
    (ENNReal.le_div_iff_mul_le (Or.inr hε.ne') (Or.inl hc)).1 (hz.trans_le (min_le_right _ _)).le
  have hlt : oddsStepScore σ B w z<z*c := by
    have hle : oddsStepScore σ B w z≤distributedOddsRate σ B z :=
      le_iSup (fun w : Icc (0:ℝ) B => oddsStepScore σ B w.val z) ⟨w,hw⟩
    exact (hle.trans (H z hzp hzδ)).trans_lt (by
      rw [mul_comm C z]
      exact ENNReal.mul_lt_mul_right hzp.ne' hzf hCc)
  obtain ⟨r,⟨p,m,hm,Hm⟩,hr⟩ := sInf_lt_iff.mp hlt
  rw [Hm] at hr
  have hmc : m≤c := (ENNReal.mul_le_mul_iff_right hzp.ne' hzf).1
    (le_trans le_add_self hr.le)
  have hbudget : tapeCounts (p:Measure (OddsTape B))≤c • σ := by
    apply hm.trans
    apply Measure.le_iff.2
    intro A _
    rw [Measure.smul_apply,smul_eq_mul,Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_left hmc _
  exact ⟨p,hbudget,(lt_of_le_of_lt le_self_add hr).trans_le hzε⟩

theorem printed_linear_odds_additive_subgroups (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (B : ℝ) (hB : 0<B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) :
    (HasLinearDistributedOddsRate σ B ↔
      ∀ E : Set ℝ, MeasurableSet E → σ Eᶜ=0 → AddSubgroup.closure E=⊤) ∧
    ((∀ E : Set ℝ, MeasurableSet E → σ Eᶜ=0 → AddSubgroup.closure E=⊤) ↔
      HasNonzeroACSignedCoupling σ) := by
  have h12 (h : HasLinearDistributedOddsRate σ B) :
      ∀ E : Set ℝ, MeasurableSet E → σ Eᶜ=0 → AddSubgroup.closure E=⊤ := by
    obtain ⟨C,hC,HC⟩ := linear_odds_rate_has_bounded_approximate_paths σ h
    haveI : IsFiniteMeasure (C • σ) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
      exact lt_top_iff_ne_top.mpr hC⟩
    intro E hE hEfull
    apply subgroup_eq_top_of_contains_interval hB
    intro w hw
    obtain ⟨p,hc,he⟩ := exact_tape_of_approx (C • σ) (HC w hw)
    exact exact_tape_hit_all_full_sets σ hC E hE hEfull p hc he
  have h23 := full_measure_groups_give_ac_signed_coupling σ B hB.le hσ
  have h31 (h : HasNonzeroACSignedCoupling σ) : HasLinearDistributedOddsRate σ B := by
    obtain ⟨C,hC,HC⟩ := ac_signed_coupling_bounded_exact_paths σ B hB.le h
    refine ⟨C,hC,1,zero_lt_one,?_⟩
    intro z _ _
    unfold distributedOddsRate
    apply iSup_le
    intro w
    obtain ⟨n,q,hp,hc,hv⟩ := HC w.val w.property
    letI : IsProbabilityMeasure q := hp
    obtain ⟨p,hcp,herr⟩ := finite_path_maps_to_exact_tape σ hB.le hσ q hc hv
    unfold oddsStepScore
    have hscore : tapeError w.val (p:Measure (OddsTape B))+z*C=z*C := by rw [herr,zero_add]
    rw [mul_comm C z,←hscore]
    exact sInf_le ⟨p,C,hcp,rfl⟩
  exact ⟨⟨h12,fun h => h31 (h23 h)⟩,⟨h23,fun h => h12 (h31 h)⟩⟩

#print axioms printed_linear_odds_additive_subgroups

abbrev FiniteOddsPath (B : ℝ) := Σ n : ℕ, Fin n → Bool×Icc (0:ℝ) B

def odFinitePrefix {B : ℝ} (n : ℕ) (p : OddsTape B) : FiniteOddsPath B :=
  ⟨n,fun i => p.2 i.val⟩

theorem measurable_odFinitePrefix {B : ℝ} (n : ℕ) : Measurable (@odFinitePrefix B n) := by
  have hm : Measurable (fun x : Fin n → Bool×Icc (0:ℝ) B => (⟨n,x⟩ : FiniteOddsPath B)) :=
    measurable_iff_comap_le.mpr (by
      let mk (k : ℕ) (x : Fin k → Bool×Icc (0:ℝ) B) : FiniteOddsPath B := ⟨k,x⟩
      change MeasurableSpace.comap (mk n) (⨅ a : ℕ, MeasurableSpace.map (mk a) inferInstance) ≤ _
      exact MeasurableSpace.comap_le_iff_le_map.mpr (iInf_le _ n))
  exact hm.comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).comp measurable_snd)

noncomputable def odDecode {B : ℝ} (p : OddsTape B) : FiniteOddsPath B :=
  if h : ∃ n,p∈odStop n then odFinitePrefix (Nat.find h) p else ⟨0,fun i => i.elim0⟩

theorem odDecode_at_stop {B : ℝ} {p : OddsTape B} {n : ℕ} (h : p∈odStop n) :
    odDecode p=odFinitePrefix n p := by
  unfold odDecode
  rw [dite_eq_left ⟨n,h⟩]
  congr 1
  exact odStop_unique (Nat.find_spec (show ∃ n,p∈odStop n from ⟨n,h⟩)) h

theorem measurable_odDecode (B : ℝ) : Measurable (@odDecode B) := by
  classical
  intro A hA
  let empty : FiniteOddsPath B := ⟨0,fun i => i.elim0⟩
  have he : @odDecode B ⁻¹' A = (⋃ n, odStop n∩odFinitePrefix n ⁻¹' A) ∪
      if empty∈A then (⋃ n : ℕ,@odStop B n)ᶜ else ∅ := by
    ext p
    by_cases h : ∃ n,p∈odStop n
    · obtain ⟨n,hn⟩ := h
      rw [mem_preimage,odDecode_at_stop hn]
      constructor
      · exact fun hp => Or.inl (mem_iUnion.2 ⟨n,hn,hp⟩)
      · rintro (hp|hp)
        · obtain ⟨m,hm,hi⟩ := mem_iUnion.1 hp
          rwa [odStop_unique hm hn] at hi
        · split at hp
          · exact (hp (mem_iUnion.2 ⟨n,hn⟩)).elim
          · exact hp.elim
    · have hh : p∉⋃ n,@odStop B n := mt mem_iUnion.1 h
      have hj : p∉⋃ n,@odStop B n∩odFinitePrefix n ⁻¹' A :=
        mt (fun hp => mem_iUnion.2 ((mem_iUnion.1 hp).imp (fun _ H => H.1))) hh
      rw [mem_preimage,show odDecode p=empty from dite_eq_right h]
      by_cases hz : empty∈A
      · simpa only [hz,ite_true,mem_union,not_or,hj,false_or,mem_compl_iff,true_iff] using hh
      · simp only [hz,ite_false,mem_union,hj,mem_empty_iff_false,or_self]
  rw [he]
  apply MeasurableSet.union
  · exact MeasurableSet.iUnion fun n =>
      (isClopen_odStop _ _).isOpen.measurableSet.inter (measurable_odFinitePrefix _ hA)
  · split
    · exact (MeasurableSet.iUnion fun n => (isClopen_odStop _ _).isOpen.measurableSet).compl
    · exact MeasurableSet.empty

theorem measurable_from_odList {A : Type*} [MeasurableSpace A] {B : ℝ}
    (f : FiniteOddsPath B→A) (h : ∀ n, Measurable (fun x : Fin n→Bool×Icc (0:ℝ) B => f ⟨n,x⟩)) :
    Measurable f := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap f inferInstance ≤ ⨅ n, MeasurableSpace.map (Sigma.mk n) inferInstance
  apply le_iInf
  intro i
  rw [←MeasurableSpace.comap_le_iff_le_map,MeasurableSpace.comap_comp]
  exact (h i).comap_le

def odListValue {B : ℝ} (p : FiniteOddsPath B) : ℝ :=
  ∑ i : Fin p.1, if (p.2 i).1 then (p.2 i).2.val else -(p.2 i).2.val

def odListEvent {B : ℝ} (i : ℕ) (A : Set ℝ) : Set (FiniteOddsPath B) :=
  {p | ∃ h : i<p.1,(p.2 ⟨i,h⟩).2.val∈A}

theorem odListValue_at_prefix {B : ℝ} (n : ℕ) (p : OddsTape B) :
    odListValue (odFinitePrefix n p)=odValue n p := by
  unfold odListValue odFinitePrefix odValue
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => if (p.2 i).1 then odSize i p else -(odSize i p)) n

theorem odListEvent_measurable {B : ℝ} (i : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (@odListEvent B i A) := by
  apply measurableSet_setOfPred.mpr
  apply measurable_from_odList
  intro n
  apply measurableSet_setOfPred.mp
  by_cases h : i<n
  · have hm : Measurable (fun x : Fin n→Bool×Icc (0:ℝ) B => (x ⟨i,h⟩).2.val) :=
      measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply _))
    convert hm hA using 1
    ext x
    simp [h]
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set (Fin n→Bool×Icc (0:ℝ) B))) using 1
    ext x
    simp [h]

theorem odListValue_measurable {B : ℝ} : Measurable (@odListValue B) := by
  apply measurable_from_odList
  intro n
  change Measurable (fun x : Fin n→Bool×Icc (0:ℝ) B =>
    ∑ i : Fin n, if (x i).1 then (x i).2.val else -(x i).2.val)
  apply Finset.measurable_sum
  intro i _
  have h : Measurable (fun x : Fin n→Bool×Icc (0:ℝ) B => (x i).2.val) :=
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_pi_apply i))
  exact Measurable.ite ((measurable_fst.comp (measurable_pi_apply i)) (measurableSet_singleton true))
    h h.neg

theorem odDecode_preserves_physical_budget_and_error {B w : ℝ} (μ : Measure (OddsTape B))
    (hfinite : tapeCounts μ univ≠∞) :
    let P := μ.map odDecode
    (∀ A : Set ℝ, MeasurableSet A → tapeCounts μ A=∑' j, P (odListEvent j A)) ∧
      tapeError w μ=∫⁻ a, ENNReal.ofReal (abs (w-odListValue a)) ∂P := by
  let P := μ.map odDecode
  have hprob : ∀ᵐ x ∂μ, ∃ n,x∈odStop n := any_finite_count_budget_stops hfinite
  have hclock {p : OddsTape B} {n : ℕ} (hp : p∈odStop n) (j : ℕ) :
      p∈odActive j ↔ j<n := by
    constructor
    · intro hj
      by_contra! h
      exact Bool.noConfusion (hp.2.symm.trans (hj n h))
    · exact fun hj k hk => hp.1 k (hk.trans_lt hj)
  constructor
  · intro A hA
    rw [tapeCounts_apply μ hA]
    apply tsum_congr
    intro j
    rw [Measure.map_apply (measurable_odDecode B) (odListEvent_measurable j hA)]
    apply measure_congr
    filter_upwards [hprob] with x hx
    obtain ⟨n,hn⟩ := hx
    apply propext
    change (odSize j x∈A ∧ x∈odActive j) ↔ odDecode x∈odListEvent j A
    rw [odDecode_at_stop hn,hclock hn j]
    simp [odFinitePrefix,odListEvent,odSize,and_comm]
  · have hm : Measurable (fun a : FiniteOddsPath B => ENNReal.ofReal (abs (w-odListValue a))) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_const.sub odListValue_measurable))
    rw [lintegral_map hm (measurable_odDecode B)]
    apply lintegral_congr_ae
    filter_upwards [hprob] with x hx
    obtain ⟨n,hn⟩ := hx
    rw [odDecode_at_stop hn,odListValue_at_prefix,odSum_eq hn]

theorem positive_ac_part_iff_nonzero_ac_sublaw (q : Measure ℝ) [IsFiniteMeasure q] :
    volume.withDensity (q.rnDeriv volume)≠0 ↔ ∃ a : Measure ℝ, a≠0 ∧ a≪volume ∧ a≤q := by
  constructor
  · exact fun h => ⟨volume.withDensity (q.rnDeriv volume),h,withDensity_absolutelyContinuous _ _,
      Measure.withDensity_rnDeriv_le _ _⟩
  · rintro ⟨a,ha,hac,hle⟩ h0
    have hh := hle.absolutelyContinuous.withDensity_rnDeriv hac
    rw [h0] at hh
    exact ha (Measure.measure_univ_eq_zero.1 (hh (by simp)))

#print axioms odDecode_preserves_physical_budget_and_error
#print axioms positive_ac_part_iff_nonzero_ac_sublaw

def odEncode {B : ℝ} (hB : 0≤B) (p : FiniteOddsPath B) : OddsTape B :=
  (fun j => decide (j=p.1), fun j => if h : j<p.1 then p.2 ⟨j,h⟩ else (false,⟨0,le_rfl,hB⟩))

theorem measurable_odEncode {B : ℝ} (hB : 0≤B) : Measurable (odEncode hB) := by
  apply measurable_from_odList
  intro n
  change Measurable (fun x : Fin n→Bool×Icc (0:ℝ) B =>
    ((fun j : ℕ => decide (j=n)),fun j : ℕ => if h : j<n then x ⟨j,h⟩ else (false,⟨0,le_rfl,hB⟩)))
  apply measurable_const.prodMk
  apply measurable_pi_iff.2
  intro j
  by_cases h : j<n
  · simpa only [dite_eq_left h] using
      (measurable_pi_apply (⟨j,h⟩ : Fin n) : Measurable (fun x : Fin n→Bool×Icc (0:ℝ) B => x ⟨j,h⟩))
  · simpa only [dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Fin n→Bool×Icc (0:ℝ) B => (false,(⟨0,le_rfl,hB⟩ : Icc (0:ℝ) B))))

theorem odEncode_stops {B : ℝ} (hB : 0≤B) (p : FiniteOddsPath B) : odEncode hB p∈odStop p.1 := by
  constructor
  · intro i hi
    simp [odEncode,hi.ne]
  · simp [odEncode]

theorem odEncode_alive {B : ℝ} (hB : 0≤B) (x : FiniteOddsPath B) (j : ℕ) :
    odEncode hB x∈odActive j ↔ j<x.1 := by
  constructor
  · intro h
    by_contra! hj
    have hh := h x.1 hj
    simp [odEncode] at hh
  · intro hj i hi
    simp [odEncode,(hi.trans_lt hj).ne]

theorem odEncode_preserves_physical_budget_and_error {B w : ℝ} (hB : 0≤B)
    (P : Measure (FiniteOddsPath B)) :
    let μ := P.map (odEncode hB)
    (∀ A : Set ℝ, MeasurableSet A → tapeCounts μ A=∑' j, P (odListEvent j A)) ∧
      tapeError w μ=∫⁻ a, ENNReal.ofReal (abs (w-odListValue a)) ∂P := by
  constructor
  · intro A hA
    rw [tapeCounts_apply _ hA]
    apply tsum_congr
    intro j
    rw [Measure.map_apply (measurable_odEncode hB) (((continuous_odSize B j).measurable hA).inter
      (isClopen_odActive B j).isOpen.measurableSet)]
    congr 1
    ext p
    by_cases h : j<p.1
    · simp [odEncode,odSize,h,odListEvent]
      exact fun _ => (odEncode_alive hB p j).2 h
    · simp only [mem_preimage,mem_inter_iff,odEncode_alive,odListEvent,mem_ofPred_eq]
      simp [h]
  · unfold tapeError
    have hm : Measurable (fun a : OddsTape B => ENNReal.ofReal (abs (w-odSum a))) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_const.sub (measurable_odSum B)))
    rw [lintegral_map hm (measurable_odEncode hB)]
    apply lintegral_congr
    intro p
    rw [odSum_eq (odEncode_stops hB p)]
    have he : odFinitePrefix p.1 (odEncode hB p)=p := by
      cases p with
      | mk n x =>
          change (⟨n,fun i : Fin n => (odEncode hB (⟨n,x⟩ : FiniteOddsPath B)).2 i.val⟩ : FiniteOddsPath B)=⟨n,x⟩
          congr 1
          funext i
          simp [odEncode,i.isLt]
    rw [←odListValue_at_prefix,he]

noncomputable def literalFinitePathScore (σ : Measure ℝ) (B w : ℝ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (P : ProbabilityMeasure (FiniteOddsPath B)) (m : ℝ≥0∞),
     (∀ A : Set ℝ, MeasurableSet A →
       (∑' j,(P:Measure (FiniteOddsPath B)) (odListEvent j A))≤(m • σ) A) ∧
     r=(∫⁻ p, ENNReal.ofReal (abs (w-odListValue p)) ∂(P:Measure (FiniteOddsPath B)))+z*m}

theorem oddsStepScore_is_literal_finite_path (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (B w : ℝ) (hB : 0≤B) (z : ℝ≥0∞) (hz : 0<z) :
    oddsStepScore σ B w z=literalFinitePathScore σ B w z := by
  apply le_antisymm
  · unfold literalFinitePathScore
    apply le_sInf
    rintro r ⟨P,m,hc,hr⟩
    let μ := (P:Measure (FiniteOddsPath B)).map (odEncode hB)
    have hμ : IsProbabilityMeasure μ := ⟨by rw [show μ=_ from rfl,
      Measure.map_apply (measurable_odEncode hB) MeasurableSet.univ,preimage_univ,measure_univ]⟩
    obtain ⟨hca,he⟩ := odEncode_preserves_physical_budget_and_error (w:=w) hB
      (P:Measure (FiniteOddsPath B))
    have H : tapeCounts μ≤m • σ := Measure.le_iff.2 (fun A hA => (hca A hA).trans_le (hc A hA))
    apply sInf_le
    exact ⟨⟨μ,hμ⟩,m,H,hr.trans (congrArg (fun e => e+z*m) he.symm)⟩
  · unfold oddsStepScore
    apply le_sInf
    rintro r ⟨p,m,hc,hr⟩
    by_cases hm : m=∞
    · have hrt : r=∞ := by rw [hr,hm,ENNReal.mul_top hz.ne',add_top]
      rw [hrt]; exact le_top
    · have hfinite : tapeCounts (p:Measure (OddsTape B)) univ≠∞ := by
        apply ne_top_of_le_ne_top ?_ (hc univ)
        rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
        exact hm
      let P := (p:Measure (OddsTape B)).map odDecode
      have hP : IsProbabilityMeasure P := ⟨by rw [show P=_ from rfl,
        Measure.map_apply (measurable_odDecode B) MeasurableSet.univ,preimage_univ,measure_univ]⟩
      obtain ⟨hca,he⟩ := odDecode_preserves_physical_budget_and_error (w:=w)
        (p:Measure (OddsTape B)) hfinite
      apply sInf_le
      exact ⟨⟨P,hP⟩,m,fun A hA => (hca A hA).symm.trans_le (hc A),hr.trans
        (congrArg (fun e => e+z*m) he)⟩

#print axioms oddsStepScore_is_literal_finite_path

open InvariantsUniversality.Transport.Quotas

abbrev OddsOpenQuota := ({U : Set ℝ // IsOpen U}×ℕ) ⊕ (ℕ×ℕ)

def oddsQuotaRead {B : ℝ} (w : ℝ) (j : OddsOpenQuota) (p : ProbabilityMeasure (OddsTape B)) : ℝ :=
  match j with
  | Sum.inl (U,N) => ∑ i ∈ Finset.range N, (p : Measure (OddsTape B)).real (odSize i ⁻¹' U.val ∩ odActive i)
  | Sum.inr (n,k) => (p : Measure (OddsTape B)).real (odMistake w (1/((k:ℝ)+1)) n)

noncomputable def oddsQuotaPrice (j : OddsOpenQuota) (y : ℝ) : ℝ :=
  match j with
  | Sum.inl (U,_) => if y∈U.val then 1 else 0
  | Sum.inr _ => 0

def oddsQuotaDefectPrice (j : OddsOpenQuota) : ℝ :=
  match j with
  | Sum.inl _ => 0
  | Sum.inr (_,k) => (k:ℝ)+1

def oddsQuotaMarginalCoefficient (σ : Measure ℝ) (j : OddsOpenQuota) : ℝ :=
  match j with
  | Sum.inl (U,_) => σ.real U.val
  | Sum.inr _ => 0

theorem measurable_oddsQuotaPrice (j : OddsOpenQuota) : Measurable (oddsQuotaPrice j) := by
  cases j with
  | inl J => exact Measurable.ite J.1.property.measurableSet measurable_const measurable_const
  | inr J => exact measurable_const

theorem integral_oddsQuotaPrice (σ : Measure ℝ) [IsFiniteMeasure σ] (j : OddsOpenQuota) :
    (∫ x,oddsQuotaPrice j x ∂σ)=oddsQuotaMarginalCoefficient σ j := by
  cases j with
  | inl J =>
      change (∫ x,J.1.val.indicator (fun _ => (1:ℝ)) x ∂σ)=σ.real J.1.val
      rw [integral_indicator_const _ J.1.property.measurableSet,smul_eq_mul,mul_one]
  | inr J => simp [oddsQuotaPrice,oddsQuotaMarginalCoefficient]

theorem real_probability_open_lsc {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {U : Set X} (hU : IsOpen U) :
    LowerSemicontinuous (fun p : ProbabilityMeasure X => (p : Measure X).real U) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  by_cases hr : 0≤r
  · have h : (fun p : ProbabilityMeasure X => (p : Measure X).real U) ⁻¹' Ioi r =
        (fun p : ProbabilityMeasure X => (p : Measure X) U) ⁻¹' Ioi (ENNReal.ofReal r) := by
      ext p
      change r<((p : Measure X) U).toReal ↔ ENNReal.ofReal r<(p:Measure X) U
      by_cases hp : 0<((p : Measure X) U).toReal
      · rw [←ENNReal.ofReal_lt_ofReal_iff hp,ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · have hz : ((p:Measure X) U).toReal=0 := le_antisymm (le_of_not_gt hp) ENNReal.toReal_nonneg
        have hU0 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).1
          (by simpa only [ENNReal.toReal_zero] using hz)
        rw [hz,hU0]
        exact (iff_false_intro (not_lt_of_ge hr)).trans (iff_false_intro (not_lt_of_ge zero_le)).symm
    rw [h]
    exact (lowerSemicontinuous_prob_eval hU).isOpen_preimage _
  · have he : (fun p : ProbabilityMeasure X => (p : Measure X).real U) ⁻¹' Ioi r=univ := by
      ext p
      simpa only [mem_preimage,mem_Ioi,mem_univ,iff_true] using
        (lt_of_lt_of_le (lt_of_not_ge hr) (measureReal_nonneg (μ:=(p:Measure X)) (s:=U)))
    rw [he]
    exact isOpen_univ

theorem oddsQuotaRead_lsc {B : ℝ} (w : ℝ) (j : OddsOpenQuota) :
    LowerSemicontinuous (@oddsQuotaRead B w j) := by
  cases j with
  | inr j => exact real_probability_open_lsc (isOpen_odMistake B w _ _)
  | inl j =>
      obtain ⟨U,N⟩ := j
      unfold oddsQuotaRead
      have H (S : Finset ℕ) : LowerSemicontinuous (fun p : ProbabilityMeasure (OddsTape B) =>
        ∑ i ∈ S,(p:Measure (OddsTape B)).real (odSize i ⁻¹' U.val∩odActive i)) := by
        classical
        induction S using Finset.induction_on with
        | empty => simpa using (lowerSemicontinuous_const :
            LowerSemicontinuous (fun _ : ProbabilityMeasure (OddsTape B) => (0:ℝ)))
        | insert i S hi hs =>
            simp only [Finset.sum_insert hi]
            exact (real_probability_open_lsc ((U.property.preimage (continuous_odSize _ _)).inter
              (isClopen_odActive _ _).isOpen)).add hs
      exact H _

theorem prob_mix_measureReal_general {X : Type*} [MeasurableSpace X] (p q : ProbabilityMeasure X) (a b : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    ∃ r : ProbabilityMeasure X,∀ E, (r : Measure X).real E=
      a*(p : Measure X).real E+b*(q : Measure X).real E := by
  let R : Measure X := ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X)
  have hR : IsProbabilityMeasure R := ⟨by
    simp only [R,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [←ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]⟩
  refine ⟨⟨R,hR⟩,fun E => ?_⟩
  change R.real E=_
  simp only [R,measureReal_def,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]

theorem oddsQuotaRead_mixes {B : ℝ} (w : ℝ) :
    JointQuotaMix (fun j (p : ProbabilityMeasure (OddsTape B)) => -oddsQuotaRead w j p) := by
  intro p q a b ha hb hab
  obtain ⟨r,hr⟩ := prob_mix_measureReal_general p q a b ha hb hab
  refine ⟨r,?_⟩
  intro j
  apply le_of_eq
  cases j with
  | inl J =>
      unfold oddsQuotaRead
      simp only [hr,Finset.sum_add_distrib,←Finset.mul_sum]
      ring
  | inr J =>
      simp only [oddsQuotaRead,hr]
      ring

theorem oddsQuotas_le_count_cap (σ : Measure ℝ) [IsProbabilityMeasure σ] (M : ℝ≥0)
    {B w : ℝ} (p : ProbabilityMeasure (OddsTape B))
    (h : ∀ j, oddsQuotaRead w j p ≤ (M:ℝ)*oddsQuotaMarginalCoefficient σ j) :
    tapeCounts (p:Measure (OddsTape B))≤M • σ ∧
      ∀ n, (p:Measure (OddsTape B)) (odStop n ∩ {x | odValue n x≠w})=0 := by
  constructor
  · apply le_of_open_measure_budget
    intro U hU
    rw [tapeCounts_apply _ hU.measurableSet,ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro n
    have hn := h (Sum.inl (⟨U,hU⟩,n))
    rw [Measure.coe_nnreal_smul_apply]
    apply (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))).1
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),ENNReal.toReal_mul,ENNReal.coe_toReal]
    exact hn
  · intro n
    have hh (k : ℕ) : (p:Measure (OddsTape B)) (odMistake w (1/((k:ℝ)+1)) n)=0 := by
      have hx := h (Sum.inr (n,k))
      change ((p:Measure (OddsTape B)).real (odMistake w (1/((k:ℝ)+1)) n))≤(M:ℝ)*0 at hx
      rw [mul_zero] at hx
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).1
        (by simpa only [ENNReal.toReal_zero,measureReal_def] using le_antisymm hx measureReal_nonneg)
    have he : odStop n ∩ {x : OddsTape B | odValue n x ≠ w} =
        ⋃ k : ℕ, odMistake w (1/((k:ℝ)+1)) n := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        have ha : 0 < abs (w-odValue n x) := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx.2))
        obtain ⟨k,hk⟩ := exists_nat_gt (1/abs (w-odValue n x))
        refine ⟨k,hx.1,?_⟩
        change 1/((k:ℝ)+1)<abs (w-odValue n x)
        apply (div_lt_iff₀ (by positivity)).2
        have he := (div_lt_iff₀ ha).1 hk
        rw [mul_add,mul_one]
        linarith
      · rintro ⟨k,hst,hv⟩
        refine ⟨hst,?_⟩
        intro H
        change odValue n x=w at H
        change 1/((k:ℝ)+1)<abs (w-odValue n x) at hv
        rw [H,sub_self,abs_zero] at hv
        exact hv.not_ge (by positivity)
    rw [he]
    exact measure_iUnion_null_iff.2 hh

#print axioms oddsQuotaRead_lsc
#print axioms oddsQuotaRead_mixes
#print axioms oddsQuotas_le_count_cap

theorem oddsQuotaRead_dirac_at_finite_word {B : ℝ} (hB : 0≤B)
    (w : ℝ) (j : OddsOpenQuota) (x : FiniteOddsPath B) :
    oddsQuotaRead w j (⟨Measure.dirac (odEncode hB x),inferInstance⟩ : ProbabilityMeasure (OddsTape B)) ≤
      (∑ i : Fin x.1, oddsQuotaPrice j (x.2 i).2.val)+
        oddsQuotaDefectPrice j * abs (w-odListValue x) := by
  classical
  cases j with
  | inl J =>
      obtain ⟨U,N⟩ := J
      change (∑ i∈Finset.range N, (Measure.dirac (odEncode hB x)).real
        (odSize i ⁻¹' U.val∩odActive i)) ≤
        (∑ i : Fin x.1,if (x.2 i).2.val∈U.val then 1 else 0)+(0:ℝ)*_
      rw [zero_mul,add_zero,Finset.sum_fin_eq_sum_range]
      let c (i : ℕ) := if h : i<x.1 then (if (x.2 ⟨i,h⟩).2.val∈U.val then (1:ℝ) else 0) else 0
      change _ ≤ ∑ i∈Finset.range x.1,c i
      have he (i : ℕ) : (Measure.dirac (odEncode hB x)).real (odSize i ⁻¹' U.val∩odActive i)=c i := by
        rw [measureReal_def,Measure.dirac_apply' _
          (((continuous_odSize _ _).measurable U.property.measurableSet).inter
            (isClopen_odActive _ _).isOpen.measurableSet)]
        by_cases hi : i<x.1
        · have ha := (odEncode_alive hB x i).2 hi
          have hb : odSize i (odEncode hB x)=(x.2 ⟨i,hi⟩).2.val := by
            simp only [odSize,odEncode,dite_eq_left hi]
          by_cases hU : (x.2 ⟨i,hi⟩).2.val∈U.val
          · simp [Set.indicator,mem_inter_iff,ha,hb,hU,c,hi]
          · simp [Set.indicator,mem_inter_iff,ha,hb,hU,c,hi]
        · have ha : odEncode hB x∉odActive i := mt (odEncode_alive hB x i).1 hi
          simp [Set.indicator,mem_inter_iff,ha,c,hi]
      rw [Finset.sum_congr rfl (fun i _ => he i)]
      have hsub : ∑ i ∈ Finset.range N,c i = ∑ i ∈ Finset.range N∩Finset.range x.1,c i := by
        apply (Finset.sum_subset (Finset.inter_subset_left) ?_).symm
        intro j hj hj'
        have hnot : j∉Finset.range x.1 := fun h => hj' (Finset.mem_inter.2 ⟨hj,h⟩)
        simp [c,mt Finset.mem_range.2 hnot]
      rw [hsub]
      have hc' (i : ℕ) : 0≤c i := by
        unfold c
        split
        · split <;> norm_num
        · norm_num
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => hc' i)
  | inr J =>
      obtain ⟨n,k⟩ := J
      change (Measure.dirac (odEncode hB x)).real (odMistake w (1/((k:ℝ)+1)) n)≤
        (∑ _ : Fin x.1, (0:ℝ))+((k:ℝ)+1)*abs (w-odListValue x)
      rw [Finset.sum_const_zero,zero_add,measureReal_def,
        Measure.dirac_apply' _ (isOpen_odMistake B w _ _).measurableSet]
      by_cases hx : odEncode hB x∈odMistake w (1/((k:ℝ)+1)) n
      · have hn := odStop_unique (odEncode_stops hB x) hx.1
        have he : odFinitePrefix x.1 (odEncode hB x)=x := by
          cases x with
          | mk n x =>
              change (⟨n,fun i : Fin n => (odEncode hB (⟨n,x⟩ : FiniteOddsPath B)).2 i.val⟩ : FiniteOddsPath B)=⟨n,x⟩
              congr 1
              funext i
              simp [odEncode,i.isLt]
        have hv := hx.2
        change 1/((k:ℝ)+1)<abs (w-odValue n (odEncode hB x)) at hv
        rw [←hn,←odListValue_at_prefix,he] at hv
        simp only [Set.indicator_of_mem hx,Pi.one_apply,ENNReal.toReal_one]
        rw [mul_comm]
        exact ((div_lt_iff₀ (by positivity)).1 hv).le
      · simp only [Set.indicator_of_notMem hx,ENNReal.toReal_zero]
        positivity

set_option maxHeartbeats 1200000 in
theorem bounded_count_failure_finite_price (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (M : ℝ≥0) {B w : ℝ} (hB : 0≤B)
    (hno : ¬∃ p : ProbabilityMeasure (OddsTape B),
      tapeCounts (p:Measure (OddsTape B))≤M • σ ∧
        ∀ n,(p:Measure (OddsTape B)) (odStop n ∩ {x | odValue n x≠w})=0) :
    ∃ (c : ℝ→ℝ) (m b : ℝ), Measurable c ∧ Integrable c σ ∧ (∀ y,0≤c y) ∧
      0<b ∧ (M:ℝ)*(∫ y,c y ∂σ)<m ∧
      ∀ x : FiniteOddsPath B,m≤(∑ i : Fin x.1,c (x.2 i).2.val)+b*abs (w-odListValue x) := by
  classical
  let zeroTape : OddsTape B := (fun _ => true,fun _ => (false,⟨0,le_rfl,hB⟩))
  letI : Nonempty (ProbabilityMeasure (OddsTape B)) := ⟨⟨Measure.dirac zeroTape,inferInstance⟩⟩
  let g (j : OddsOpenQuota) (p : ProbabilityMeasure (OddsTape B)) := -oddsQuotaRead w j p
  let a (j : OddsOpenQuota) := -(M:ℝ)*oddsQuotaMarginalCoefficient σ j
  have hg (j : OddsOpenQuota) : UpperSemicontinuous (g j) := (oddsQuotaRead_lsc w j).neg
  have hmix : JointQuotaMix g := oddsQuotaRead_mixes w
  have hbad : ¬∃ p,∀ j,a j≤g j p := by
    rintro ⟨p,h⟩
    exact hno ⟨p,oddsQuotas_le_count_cap σ M p (fun j => by have H := h j; dsimp [a,g] at H; linarith)⟩
  have hprice : ¬∀ r : OddsOpenQuota→₀ℚ,(∀ j,0≤r j) →
      ∃ p : ProbabilityMeasure (OddsTape B),quotaWeight r a≤quotaWeight r (fun j => g j p) :=
    fun h => hbad ((compact_quotas_iff_rational_tests g a hg hmix).2 h)
  push Not at hprice
  obtain ⟨r,hr,hbad'⟩ := hprice
  obtain ⟨P,hP,hmax⟩ := quotaSupport_attained (fun p => quotaWeight r (fun j => g j p))
    (quotaWeight_usc g hg r hr)
  let m := -(quotaSupport (fun p => quotaWeight r (fun j => g j p)))
  let b := quotaWeight r oddsQuotaDefectPrice
  let c (y : ℝ) := quotaWeight r (fun j => oddsQuotaPrice j y)
  have hci (j : OddsOpenQuota) : Integrable (oddsQuotaPrice j) σ := by
    cases j with
    | inl J =>
        change Integrable (J.1.val.indicator (fun _ => (1:ℝ))) σ
        exact (integrable_const (μ:=σ) (1:ℝ)).indicator J.1.property.measurableSet
    | inr J => exact integrable_zero _ _ _
  have hm : Measurable c := by
    simp only [c,quotaWeight,Finsupp.sum,Rat.smul_def]
    exact Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul (measurable_oddsQuotaPrice j))
  have hI : Integrable c σ := by
    simp only [c,quotaWeight,Finsupp.sum,Rat.smul_def]
    exact integrable_finsetSum _ (fun j _ => (hci j).const_mul _)
  have hc (y : ℝ) : 0≤c y := by
    unfold c quotaWeight Finsupp.sum
    simp only [Rat.smul_def]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (Rat.cast_nonneg.2 (hr j))
    cases j with
    | inl j =>
        change 0≤(if y∈j.1.val then (1:ℝ) else 0)
        split <;> norm_num
    | inr j => exact le_rfl
  have hbudget : (∫ y,c y ∂σ)=quotaWeight r (oddsQuotaMarginalCoefficient σ) := by
    unfold c quotaWeight Finsupp.sum
    simp only [Rat.smul_def]
    rw [integral_finsetSum _ (fun j _ => (hci j).const_mul _)]
    simp only [integral_const_mul,integral_oddsQuotaPrice]
  have hval : (M:ℝ)*(∫ y,c y ∂σ)<m := by
    have HH := hbad' P
    rw [hP] at HH
    have he : quotaWeight r a=-(M:ℝ)*quotaWeight r (oddsQuotaMarginalCoefficient σ) := by
      simp only [a,quotaWeight,Finsupp.sum,Rat.smul_def,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he] at HH
    rw [hbudget]
    dsimp [m]
    linarith
  have hlower (x : FiniteOddsPath B) :
      m≤(∑ i : Fin x.1,c (x.2 i).2.val)+b*abs (w-odListValue x) := by
    let p : ProbabilityMeasure (OddsTape B) := ⟨Measure.dirac (odEncode hB x),inferInstance⟩
    have hp := hmax p
    have hprice : m≤quotaWeight r (fun j => oddsQuotaRead w j p) := by
      have hg' : quotaWeight r (fun j => g j p)=-(quotaWeight r (fun j => oddsQuotaRead w j p)) := by
        simp only [g,quotaWeight,Finsupp.sum,Rat.smul_def,mul_neg,Finset.sum_neg_distrib]
      rw [hg'] at hp
      exact neg_le_of_neg_le hp
    apply hprice.trans
    apply (quotaWeight_mono hr (fun j => oddsQuotaRead_dirac_at_finite_word hB w j x)).trans_eq
    simp only [quotaWeight,Finsupp.sum,Rat.smul_def,c,b,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
  have hbp : 0<b := by
    let x : FiniteOddsPath B := ⟨0,fun i => i.elim0⟩
    have he := hlower x
    have hp : 0<m := (mul_nonneg M.property (integral_nonneg hc)).trans_lt hval
    have hh : 0≤abs (w-odListValue x) := abs_nonneg _
    simp only [x,Finset.univ_eq_empty,Finset.sum_empty,zero_add] at he
    by_contra! H
    exact hp.not_ge (he.trans (mul_nonpos_of_nonpos_of_nonneg H hh))
  exact ⟨c,m,b,hm,hI,hc,hbp,hval,hlower⟩

#print axioms bounded_count_failure_finite_price

def odAppendOne {B : ℝ} (p : FiniteOddsPath B) (s : Bool) (t : Icc (0:ℝ) B) :
    FiniteOddsPath B := ⟨p.1+1,Fin.append p.2 (fun _ => (s,t))⟩

theorem odListValue_appendOne {B : ℝ} (p : FiniteOddsPath B) (s : Bool) (t : Icc (0:ℝ) B) :
    odListValue (odAppendOne p s t)=odListValue p+(if s then t.val else -t.val) := by
  unfold odListValue odAppendOne
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Finset.sum_fin_eq_sum_range]
  simp

theorem odPriceValue_appendOne {B : ℝ} (p : FiniteOddsPath B) (s : Bool) (t : Icc (0:ℝ) B) (c : ℝ→ℝ) :
    (∑ i : Fin (odAppendOne p s t).1,c ((odAppendOne p s t).2 i).2.val)=
    (∑ i : Fin p.1,c (p.2 i).2.val)+c t.val := by
  unfold odAppendOne
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Finset.sum_fin_eq_sum_range]
  simp

theorem finite_price_gives_lipschitz_odds_separator (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (M : ℝ≥0) {B w : ℝ} (hw : w∈Icc (0:ℝ) B)
    (hno : ¬∃ p : ProbabilityMeasure (OddsTape B),
      tapeCounts (p:Measure (OddsTape B))≤M • σ ∧
        ∀ n,(p:Measure (OddsTape B)) (odStop n ∩ {x | odValue n x≠w})=0) :
    ∃ (c f : ℝ→ℝ), Measurable c ∧ Integrable c σ ∧ (∀ y,0≤c y) ∧
      LipschitzWith 1 f ∧ f 0=0 ∧ (∀ y,f y∈Icc (0:ℝ) B) ∧
      (∀ t∈Icc (0:ℝ) B,∀ y,abs (f (y+t)-f y)≤c t) ∧
      (M:ℝ)*(∫ t,c t ∂σ)<f w := by
  classical
  have hB : 0≤B := hw.1.trans hw.2
  obtain ⟨d,m,b,hdm,hdi,hd,hb,hmb,H⟩ := bounded_count_failure_finite_price σ M hB hno
  let c (y : ℝ) := b⁻¹*d y
  have hc (y : ℝ) : 0≤c y := mul_nonneg (inv_nonneg.mpr hb.le) (hd y)
  let empty : FiniteOddsPath B := ⟨0,fun i => i.elim0⟩
  let val (y : ℝ) (p : FiniteOddsPath B) : ℝ := abs (y-odListValue p)+∑ i : Fin p.1,c (p.2 i).2.val
  let g (y : ℝ) := sInf (range (val y))
  have hn (y : ℝ) : (range (val y)).Nonempty := ⟨val y empty,mem_range_self empty⟩
  have hbd (y : ℝ) : BddBelow (range (val y)) := ⟨0,fun z ⟨p,hp⟩ =>
    hp ▸ add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun i _ => hc _))⟩
  have hgle (y : ℝ) (p : FiniteOddsPath B) : g y≤val y p := csInf_le (hbd y) (mem_range_self _)
  have hgp (y : ℝ) : 0≤g y := le_csInf (hn y) (fun z ⟨p,hp⟩ =>
    hp ▸ add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun i _ => hc _)))
  have hE (y : ℝ) : val y empty=abs y := by simp [val,empty,odListValue]
  have h0 : g 0=0 := le_antisymm ((hgle 0 empty).trans_eq (by simp [hE])) (hgp _)
  have hl : m/b≤g w := by
    apply le_csInf (hn w)
    rintro X ⟨p,rfl⟩
    apply (div_le_iff₀ hb).2
    have he : val w p*b=b*abs (w-odListValue p)+(∑ i : Fin p.1,d (p.2 i).2.val) := by
      unfold val c
      rw [←Finset.mul_sum,mul_comm, mul_add,←mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]
    rw [he,add_comm]
    exact H p
  have hBnd : m/b≤B := ((hl.trans (hgle w empty)).trans_eq (by rw [hE,abs_of_nonneg hw.1])).trans hw.2
  have hEbudget : (M:ℝ)*(∫ t,c t ∂σ)<m/b := by
    rw [show (∫ t,c t ∂σ)=b⁻¹*∫ t,d t ∂σ from integral_const_mul _ _]
    apply (lt_div_iff₀ hb).2
    calc
      _ = (M:ℝ)*(∫ t,d t ∂σ) := by
        field_simp
      _ < _ := hmb
  have hLip (y z : ℝ) : g y≤g z+abs (y-z) := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (hn z)
    rintro L ⟨p,rfl⟩
    have H := abs_add_le (y-z) (z-odListValue p)
    rw [show y-z+(z-odListValue p)=y-odListValue p by ring] at H
    have hh := hgle y p
    unfold val at hh ⊢
    linarith
  have hshiftPlus (t : Icc (0:ℝ) B) (y : ℝ) : g (y+t.val)≤g y+c t.val := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (hn y)
    rintro L ⟨p,rfl⟩
    have H := hgle (y+t.val) (odAppendOne p true t)
    unfold val at H ⊢
    rw [odListValue_appendOne,odPriceValue_appendOne] at H
    simp only [ite_true] at H
    rw [show y+t.val-(odListValue p+t.val)=y-odListValue p by ring] at H
    linarith
  have hshiftMinus (t : Icc (0:ℝ) B) (y : ℝ) : g y≤g (y+t.val)+c t.val := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (hn (y+t.val))
    rintro L ⟨p,rfl⟩
    have H := hgle y (odAppendOne p false t)
    unfold val at H ⊢
    rw [odListValue_appendOne,odPriceValue_appendOne] at H
    simp only [Bool.false_eq_true,ite_false] at H
    rw [show y-(odListValue p+ -t.val)=y+t.val-odListValue p by ring] at H
    linarith
  let f (y : ℝ) := min B (g y)
  have hmin (x y k : ℝ) (hk : 0≤k) (hxy : g x≤g y+k) : f x≤f y+k := by
    unfold f
    rcases le_total B (g y) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hxy
  refine ⟨c,f,measurable_const.mul hdm,hdi.const_mul _,hc,?_,?_,?_,?_,hEbudget.trans_le (le_min hBnd hl)⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    have h1 := hmin x y (abs (x-y)) (abs_nonneg _) (hLip x y)
    have h2 := hmin y x (abs (y-x)) (abs_nonneg _) (hLip y x)
    rw [abs_sub_comm] at h2
    exact ⟨by linarith,by linarith⟩
  · change min B (g 0)=0
    rw [h0,min_eq_right hB]
  · exact fun y => ⟨le_min hB (hgp y),min_le_left _ _⟩
  · intro t ht y
    have h1 := hmin (y+t) y (c t) (hc t) (hshiftPlus ⟨t,ht⟩ y)
    have h2 := hmin y (y+t) (c t) (hc t) (hshiftMinus ⟨t,ht⟩ y)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms finite_price_gives_lipschitz_odds_separator

def oddsLawSupport (σ : Measure ℝ) : Set ℝ :=
  {x | ∀ ε : ℝ, 0<ε → 0<σ (Metric.ball x ε)}

theorem oddsLawSupport_borel_conull (σ : Measure ℝ) :
    IsClosed (oddsLawSupport σ) ∧ σ (oddsLawSupport σ)ᶜ=0 := by
  classical
  let I := {r : ℚ×ℚ // σ (Ioo (r.1:ℝ) (r.2:ℝ))=0}
  have he : (oddsLawSupport σ)ᶜ=⋃ r : I,Ioo (r.val.1:ℝ) (r.val.2:ℝ) := by
    ext x
    constructor
    · intro hx
      change ¬ (∀ ε : ℝ, 0<ε → 0<σ (Metric.ball x ε)) at hx
      push Not at hx
      obtain ⟨ε,hε,hz⟩ := hx
      have h₁ : x-ε<x := by linarith
      have h₂ : x<x+ε := by linarith
      obtain ⟨u,hu,hux⟩ := exists_rat_btwn h₁
      obtain ⟨v,hxv,hv⟩ := exists_rat_btwn h₂
      have hsub : Ioo (u:ℝ) v⊆Metric.ball x ε := by
        intro y hy
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
      exact mem_iUnion.2 ⟨⟨(u,v), le_antisymm ((measure_mono hsub).trans hz) zero_le⟩,hux,hxv⟩
    · rintro hx H
      obtain ⟨r,hr⟩ := mem_iUnion.1 hx
      have ho : IsOpen (Ioo (r.val.1:ℝ) (r.val.2:ℝ)) := isOpen_Ioo
      obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.1 ho x hr
      exact (H ε hε).not_ge ((measure_mono hs).trans_eq r.property)
  exact ⟨isOpen_compl_iff.1 (he ▸ isOpen_iUnion fun _ => isOpen_Ioo),
    he ▸ measure_iUnion_null_iff.2 (fun r => r.property)⟩

theorem oddsLawSupport_subset (σ : Measure ℝ) (B : ℝ) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) :
    oddsLawSupport σ ⊆ Icc (0:ℝ) B := by
  intro x hx
  by_contra h
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.1 isClosed_Icc.isOpen_compl x h
  exact (hx ε hε).not_ge ((measure_mono hsub).trans_eq hσ)

def HasSignedWord (S : Set ℝ) (w : ℝ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Bool) (v : Fin n → ℝ), (∀ i,v i∈S) ∧ signedSum s v=w

theorem generated_is_signed_word {S : Set ℝ} {x : ℝ} (h : x∈AddSubgroup.closure S) :
    HasSignedWord S x := by
  induction h using AddSubgroup.closure_induction with
  | mem u hu =>
      exact ⟨1,fun _ => true,fun _ => u,fun _ => hu,by simp [signedSum]⟩
  | zero => exact ⟨0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,by simp [signedSum]⟩
  | add x y _ _ hx hy =>
      obtain ⟨n,s,v,hs,hv⟩ := hx
      obtain ⟨m,t,a,ht,ha⟩ := hy
      refine ⟨n+m,Fin.append s t,Fin.append v a,?_,?_⟩
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simpa only [Fin.append_left] using hs j
        · intro j
          simpa only [Fin.append_right] using ht j
      · unfold signedSum
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left,Fin.append_right]
        exact congrArg₂ (·+·) hv ha
  | neg x _ H =>
      obtain ⟨n,s,v,hs,hv⟩ := H
      refine ⟨n,fun i => !(s i),v,hs,?_⟩
      rw [←hv]
      unfold signedSum
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases hsg : s i <;> simp [hsg]

#print axioms oddsLawSupport_borel_conull
#print axioms oddsLawSupport_subset
#print axioms generated_is_signed_word

theorem signed_word_approximates_with_bounded_counts (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B x ε : ℝ} (hB : 0≤B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hε : 0<ε)
    (h : HasSignedWord (oddsLawSupport σ) x) :
    ∃ (P : ProbabilityMeasure (FiniteOddsPath B)) (m : ℝ≥0∞), m≠∞ ∧
      (∀ A : Set ℝ, MeasurableSet A → (∑' j,(P:Measure (FiniteOddsPath B)) (odListEvent j A))≤(m • σ) A) ∧
      ∀ᵐ p ∂(P:Measure (FiniteOddsPath B)), abs (x-odListValue p)≤ε := by
  classical
  obtain ⟨n,s,v,hv,hx⟩ := h
  let d := ε/((n:ℝ)+1)
  have hd : 0<d := by positivity
  let V (i : Fin n) := Metric.ball (v i) d
  let c (i : Fin n) := (σ (V i))⁻¹
  have hVp (i : Fin n) : 0<σ (V i) := hv i d hd
  have hVme (i : Fin n) : MeasurableSet (V i) := Metric.isOpen_ball.measurableSet
  have hVc (i : Fin n) : σ ((V i)\Icc (0:ℝ) B)=0 :=
    measure_mono_null (sdiff_subset_compl _ _) hσ
  let clip (y : ℝ) : Icc (0:ℝ) B := ⟨max 0 (min y B),le_max_left _ _,
    max_le hB (min_le_right _ _)⟩
  have hm : Measurable clip :=
    (continuous_const.max (continuous_id.min continuous_const)).measurable.subtype_mk
  let α (i : Fin n) := c i • σ.restrict (V i)
  have hαsub (i : Fin n) : α i≤ c i • σ := by
    apply Measure.le_iff.2; intro A _
    simp only [α,Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self A) _
  have hαsupport (i : Fin n) : ∀ᵐ y ∂α i,y∈Icc (0:ℝ) B := by
    rw [ae_iff]
    change α i (Icc 0 B)ᶜ=0
    simp only [α,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Icc.compl,
      inter_comm]
    change c i*σ (V i \ Icc (0:ℝ) B)=0
    rw [hVc,mul_zero]
  let β (i : Fin n) := (α i).map clip
  have hprob (i : Fin n) : IsProbabilityMeasure (β i) := ⟨by
    simp only [β,Measure.map_apply hm MeasurableSet.univ,preimage_univ,α,Measure.smul_apply,
      smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hVp i).ne' (measure_ne_top _ _)⟩
  have hβα (i : Fin n) : (β i).map Subtype.val=α i := by
    change ((α i).map clip).map Subtype.val=α i
    rw [Measure.map_map measurable_subtype_coe hm]
    have he : (Subtype.val ∘ clip) =ᵐ[α i] id := by
      filter_upwards [hαsupport i] with y hy
      simp [clip,min_eq_left hy.2,max_eq_right hy.1]
    rw [Measure.map_congr he,Measure.map_id]
  have hβV (i : Fin n) : ∀ᵐ y ∂β i,y.val∈V i := by
    apply (ae_map_iff (measurable_subtype_coe.aemeasurable : AEMeasurable Subtype.val (β i))
      (hVme i)).1
    rw [hβα,ae_iff]
    change α i (V i)ᶜ=0
    simp only [α,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hVme i).compl]
    simp
  obtain ⟨q,hq,hqβ⟩ := finite_product_probability n β hprob
  letI : IsProbabilityMeasure q := hq
  let tag (a : Fin n→Icc (0:ℝ) B) : FiniteOddsPath B := ⟨n,fun i => (s i,a i)⟩
  have ht : Measurable tag := by
    have hh : Measurable (fun a : Fin n → Bool×Icc (0:ℝ) B => (⟨n,a⟩ : FiniteOddsPath B)) := by
      apply measurable_iff_comap_le.mpr
      let mk (k : ℕ) (x : Fin k → Bool×Icc (0:ℝ) B) : FiniteOddsPath B := ⟨k,x⟩
      change MeasurableSpace.comap (mk n) (⨅ a : ℕ, MeasurableSpace.map (mk a) inferInstance) ≤ _
      exact MeasurableSpace.comap_le_iff_le_map.mpr (iInf_le _ n)
    exact hh.comp (measurable_pi_iff.mpr fun i => measurable_const.prodMk (measurable_pi_apply i))
  let P : ProbabilityMeasure (FiniteOddsPath B) := ⟨q.map tag,⟨by
    rw [Measure.map_apply ht MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩
  let m : ℝ≥0∞ := ∑ i,c i
  have hm' : m≠∞ := ENNReal.sum_ne_top.mpr fun i _ => by
    dsimp [c]
    exact ENNReal.inv_ne_top.2 (hVp i).ne'
  refine ⟨P,m,hm',?_,?_⟩
  · intro A hA
    rw [tsum_eq_sum (s:=Finset.range n)]
    · calc
        _ = ∑ i : Fin n,α i A := by
          rw [Finset.sum_fin_eq_sum_range]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_range.1 hj
          simp only [dite_eq_left hj']
          change q.map tag (odListEvent j A)=_
          rw [Measure.map_apply ht (odListEvent_measurable j hA)]
          let i : Fin n := ⟨j,hj'⟩
          have he : tag ⁻¹' odListEvent j A = (fun a => (a i).val) ⁻¹' A := by
            ext a
            simp [tag,odListEvent,hj',i]
          rw [he]
          have hm' : Measurable (fun a : Fin n→Icc (0:ℝ) B => (a i).val) :=
            measurable_subtype_coe.comp (measurable_pi_apply _)
          rw [←Measure.map_apply hm' hA]
          have hQ : q.map (fun a : Fin n→Icc (0:ℝ) B => (a i).val)=(β i).map Subtype.val := by
            rw [←hqβ i,Measure.map_map measurable_subtype_coe (measurable_pi_apply _)]
            rfl
          rw [hQ,hβα]
        _ ≤ ∑ i : Fin n,c i*σ A := Finset.sum_le_sum (fun i _ => hαsub i A)
        _ = (m • σ) A := by rw [Measure.smul_apply,smul_eq_mul,Finset.sum_mul]
    · intro j hj
      change q.map tag (odListEvent j A)=0
      rw [Measure.map_apply ht (odListEvent_measurable j hA)]
      have hn : ¬j<n := mt Finset.mem_range.2 hj
      have h0 : tag ⁻¹' odListEvent j A=∅ := by ext a; simp [tag,odListEvent,hn]
      rw [h0,measure_empty]
  · apply (ae_map_iff ht.aemeasurable (measurableSet_le
      (continuous_abs.measurable.comp (measurable_const.sub odListValue_measurable)) measurable_const)).2
    have hclose : ∀ᵐ a ∂q,∀ i,(a i).val∈V i := by
      apply ae_all_iff.2
      intro i
      have hm' : MeasurableSet {y : Icc (0:ℝ) B | y.val∈V i} := measurable_subtype_coe (hVme i)
      have hread : Measurable (fun a : Fin n→Icc (0:ℝ) B => a i) := measurable_pi_apply i
      apply (ae_map_iff hread.aemeasurable hm').1
      rw [hqβ i]
      exact hβV i
    filter_upwards [hclose] with a ha
    change abs (x-odListValue (tag a))≤ε
    rw [←hx]
    unfold odListValue signedSum
    change abs ((∑ i, if s i then v i else -v i) -
      (∑ i, if s i then (a i).val else -(a i).val))≤ε
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ = ∑ i : Fin n, abs (v i-(a i).val) := by
        apply Finset.sum_congr rfl
        intro i _
        cases hs : s i
        · simp only [Bool.false_eq_true,ite_false]
          rw [show -v i- -(a i).val=-(v i-(a i).val) by ring,abs_neg]
        · simp
      _ ≤ ∑ _ : Fin n,d := Finset.sum_le_sum (fun i _ => by
        have hi : dist (a i).val (v i)<d := Metric.mem_ball.1 (ha i)
        rw [dist_comm,Real.dist_eq] at hi
        exact hi.le)
      _ ≤ ε := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        dsimp [d]
        rw [←mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).2
        linarith

#print axioms signed_word_approximates_with_bounded_counts

def DistributedOddsTendsToZero (σ : Measure ℝ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ δ : ℝ≥0∞, 0<δ ∧ ∀ z : ℝ≥0∞,
    0<z → z<δ → distributedOddsRate σ B z≤ENNReal.ofReal ε

theorem dense_support_gives_odds_convergence (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (B : ℝ) (hB : 0≤B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0)
    (h : Dense ((AddSubgroup.closure (oddsLawSupport σ) : AddSubgroup ℝ) : Set ℝ)) :
    DistributedOddsTendsToZero σ B := by
  classical
  intro ε hε
  let d := ε/3
  have hd : 0<d := by positivity
  let G := AddSubgroup.closure (oddsLawSupport σ)
  have hcover : Icc (0:ℝ) B⊆⋃ x : G,Metric.ball x.val d := by
    intro w _
    obtain ⟨x,hx,hxy⟩ := h.exists_dist_lt w hd
    exact mem_iUnion.2 ⟨⟨x,hx⟩,hxy⟩
  obtain ⟨S,hs⟩ := isCompact_Icc.elim_finite_subcover (fun x : G => Metric.ball x.val d)
    (fun _ => Metric.isOpen_ball) hcover
  have hlocal (x : G) := signed_word_approximates_with_bounded_counts σ hB hσ hd
    (generated_is_signed_word x.property)
  choose P m hm hcnt herr using hlocal
  let M := ∑ x ∈ S,m x
  have hM : M≠∞ := ENNReal.sum_ne_top.mpr fun i _ => hm i
  let a := ENNReal.ofReal d
  let δ := a/(M+1)
  have hδ : 0<δ := ENNReal.div_pos (ENNReal.ofReal_pos.2 hd).ne'
    (ENNReal.add_ne_top.mpr ⟨hM,by simp⟩)
  refine ⟨δ,hδ,?_⟩
  intro z hz hzδ
  have hzM : z*M≤a := by
    have hh : z*(M+1)≤a :=
      (ENNReal.le_div_iff_mul_le (Or.inr (ENNReal.ofReal_pos.2 hd).ne')
        (Or.inl (ENNReal.add_ne_top.mpr ⟨hM,by simp⟩))).1 hzδ.le
    exact (mul_le_mul_right le_self_add _).trans hh
  apply iSup_le
  intro w
  obtain ⟨x,hx,hwx⟩ := by simpa only [mem_iUnion] using hs w.property
  have hwx' : abs (w.val-x.val)<d := hwx
  rw [oddsStepScore_is_literal_finite_path σ B w.val hB z hz]
  have htest : literalFinitePathScore σ B w.val z ≤
      (∫⁻ p,ENNReal.ofReal (abs (w.val-odListValue p)) ∂(P x:Measure (FiniteOddsPath B)))+z*m x :=
    sInf_le ⟨P x,m x,hcnt x,rfl⟩
  have hlt : (∫⁻ p,ENNReal.ofReal (abs (w.val-odListValue p)) ∂(P x:Measure (FiniteOddsPath B))) ≤
      ENNReal.ofReal (d+d) := by
    rw [←mul_one (ENNReal.ofReal (d+d)),←measure_univ (μ:=(P x:Measure (FiniteOddsPath B))),
      ←lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [herr x] with p hp
    apply ENNReal.ofReal_le_ofReal
    rw [show w.val-odListValue p=(w.val-x.val)+(x.val-odListValue p) by ring]
    exact (abs_add_le _ _).trans (add_le_add hwx'.le hp)
  have hxm : m x≤M := Finset.single_le_sum (f:=m) (fun _ _ => zero_le) hx
  calc
    _ ≤ ENNReal.ofReal (d+d)+a := (htest.trans (add_le_add hlt
      ((mul_le_mul_right hxm _).trans hzM)))
    _ = ENNReal.ofReal ε := by
      rw [show a=ENNReal.ofReal d from rfl,←ENNReal.ofReal_add (by positivity) hd.le]
      congr 1
      dsimp [d]
      ring

theorem tape_sums_in_full_closed_generated_group (σ : Measure ℝ) {B : ℝ}
    {m : ℝ≥0∞} (hm : m≠∞) [IsProbabilityMeasure σ]
    {p : Measure (OddsTape B)} (hc : tapeCounts p≤m • σ) :
    ∀ᵐ x ∂p, odSum x∈AddSubgroup.closure (oddsLawSupport σ) := by
  let E := oddsLawSupport σ
  have hE := oddsLawSupport_borel_conull σ
  have hfin : tapeCounts p univ≠∞ := by
    apply ne_top_of_le_ne_top ?_ (hc univ)
    simpa using hm
  have haa : ∀ᵐ x ∂p, ∀ j, x∈odActive j → odSize j x∈E := by
    apply ae_all_iff.2
    intro j
    rw [ae_iff]
    push Not
    have he : {x : OddsTape B | x ∈ odActive j ∧ odSize j x∉E} =
        odSize j ⁻¹' Eᶜ ∩ odActive j := by ext x; simp [and_comm]
    rw [he]
    apply le_antisymm ?_ zero_le
    have H : (p (odSize j ⁻¹' Eᶜ ∩ odActive j))≤tapeCounts p Eᶜ := by
      rw [tapeCounts_apply p hE.1.measurableSet.compl,ENNReal.tsum_eq_iSup_sum]
      simpa using (le_iSup (fun F : Finset ℕ => ∑ j∈F,p (odSize j ⁻¹' Eᶜ∩odActive j)) {j})
    exact (H.trans (hc Eᶜ)).trans_eq (by
      rw [Measure.smul_apply,smul_eq_mul,show σ Eᶜ=0 from hE.2,mul_zero])
  filter_upwards [any_finite_count_budget_stops hfin,haa] with x hx ha
  obtain ⟨n,hn⟩ := hx
  rw [odSum_eq hn]
  apply (AddSubgroup.closure E).sum_mem
  intro j hj
  have hE' : odSize j x∈E := ha j (fun i hi => hn.1 i
    (hi.trans_lt (Finset.mem_range.1 hj)))
  split
  · exact AddSubgroup.subset_closure hE'
  · exact (AddSubgroup.closure E).neg_mem (AddSubgroup.subset_closure hE')

theorem odds_convergence_gives_dense_support (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (B : ℝ) (hB : 0<B) (h : DistributedOddsTendsToZero σ B) :
    Dense ((AddSubgroup.closure (oddsLawSupport σ) : AddSubgroup ℝ) : Set ℝ) := by
  let G := AddSubgroup.closure (oddsLawSupport σ)
  by_contra hG
  have htop : G.topologicalClosure≠⊤ := by
    intro htop
    apply hG
    rw [dense_iff_closure_eq]
    exact congrArg (fun H : AddSubgroup ℝ => (H:Set ℝ)) htop
  obtain ⟨w,hw,hwn⟩ : ∃ w : ℝ, w∈Icc (0:ℝ) B ∧ w∉G.topologicalClosure := by
    by_contra! he
    exact htop (subgroup_eq_top_of_contains_interval hB he)
  obtain ⟨d,hd,hdsub⟩ := Metric.isOpen_iff.1 G.isClosed_topologicalClosure.isOpen_compl w hwn
  have hlow (z : ℝ≥0∞) (hz : 0<z) : ENNReal.ofReal d≤distributedOddsRate σ B z := by
    apply le_trans ?_ (le_iSup (fun w : Icc (0:ℝ) B => oddsStepScore σ B w.val z) ⟨w,hw⟩)
    apply le_sInf
    rintro a ⟨p,m,hm,ha⟩
    by_cases hmf : m=∞
    · rw [ha,hmf,ENNReal.mul_top hz.ne',add_top]; exact le_top
    · rw [ha]
      apply le_trans ?_ le_self_add
      unfold tapeError
      rw [←mul_one (ENNReal.ofReal d),←measure_univ (μ:=(p:Measure (OddsTape B))),
        ←lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [tape_sums_in_full_closed_generated_group σ hmf hm] with x hx
      apply ENNReal.ofReal_le_ofReal
      by_contra! hbad
      have hmemb : odSum x∈Metric.ball w d := by
        rw [Metric.mem_ball,dist_comm,Real.dist_eq]
        exact hbad
      exact hdsub hmemb (AddSubgroup.le_topologicalClosure _ hx)
  obtain ⟨δ,hδ,H⟩ := h (d/2) (by positivity)
  obtain ⟨z,hz,hzδ⟩ := exists_between hδ
  have hle := (hlow z hz).trans (H z hz hzδ)
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < d)).2 (by linarith : d/2<d)).not_ge hle

theorem distributed_odds_limit_iff_dense_support (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (B : ℝ) (hB : 0<B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) :
    DistributedOddsTendsToZero σ B ↔
    Dense ((AddSubgroup.closure (oddsLawSupport σ) : AddSubgroup ℝ) : Set ℝ) :=
  ⟨odds_convergence_gives_dense_support σ B hB,dense_support_gives_odds_convergence σ B hB.le hσ⟩

#print axioms distributed_odds_limit_iff_dense_support

theorem literal_finite_path_supported_ae (σ : Measure ℝ) {B : ℝ}
    {P : ProbabilityMeasure (FiniteOddsPath B)} {m : ℝ≥0∞}
    (hcap : ∀ A : Set ℝ, MeasurableSet A →
      (∑' j,(P:Measure (FiniteOddsPath B)) (odListEvent j A))≤(m • σ) A) :
    ∀ᵐ p ∂(P:Measure (FiniteOddsPath B)),∀ i : Fin p.1,(p.2 i).2.val∈oddsLawSupport σ := by
  let S := oddsLawSupport σ
  have hin (j : ℕ) : ∀ᵐ p ∂(P:Measure (FiniteOddsPath B)),p∉odListEvent j Sᶜ := by
    rw [ae_iff]
    push Not
    have h := hcap Sᶜ (oddsLawSupport_borel_conull σ).1.measurableSet.compl
    rw [Measure.smul_apply,smul_eq_mul,(oddsLawSupport_borel_conull σ).2,mul_zero] at h
    exact le_antisymm ((ENNReal.le_tsum j).trans h) zero_le
  filter_upwards [ae_all_iff.2 hin] with p hp
  intro i
  by_contra h
  exact hp i.val ⟨i.isLt,h⟩

noncomputable def supportedFinitePathScore (σ : Measure ℝ) (B w : ℝ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (P : ProbabilityMeasure (FiniteOddsPath B)) (m : ℝ≥0∞),
     (∀ᵐ p ∂(P:Measure (FiniteOddsPath B)),∀ i : Fin p.1,(p.2 i).2.val∈oddsLawSupport σ) ∧
     (∀ A : Set ℝ, MeasurableSet A →
       (∑' j,(P:Measure (FiniteOddsPath B)) (odListEvent j A))≤(m • σ) A) ∧
     r=(∫⁻ p, ENNReal.ofReal (abs (w-odListValue p)) ∂(P:Measure (FiniteOddsPath B)))+z*m}

theorem oddsStepScore_is_literal_supported_finite_path (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (B w : ℝ) (hB : 0≤B) (z : ℝ≥0∞) (hz : 0<z) :
    oddsStepScore σ B w z=supportedFinitePathScore σ B w z := by
  rw [oddsStepScore_is_literal_finite_path σ B w hB z hz]
  unfold literalFinitePathScore supportedFinitePathScore
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨P,m,hc,hr⟩
    exact ⟨P,m,literal_finite_path_supported_ae σ hc,hc,hr⟩
  · rintro ⟨P,m,_,hc,hr⟩
    exact ⟨P,m,hc,hr⟩

#print axioms oddsStepScore_is_literal_supported_finite_path

end InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.style.haveILetI false
namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

abbrev UnitOddsRow := Icc (0:ℝ) 1

def oddsZero : UnitOddsRow := ⟨0,le_rfl,zero_le_one⟩

def oddsOne : UnitOddsRow := ⟨1,zero_le_one,le_rfl⟩

theorem binary_isometry_aligned_cuts {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    (hT : ∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val)) :
    ∃ C : Set Ω, MeasurableSet C ∧
      (∀ x,(T x C).toReal=x.val ∧ (T x Cᶜ).toReal=1-x.val) ∧
      (∀ a b : UnitOddsRow,a.val≤b.val →
        (T a).restrict C ≤ (T b).restrict C ∧ (T b).restrict Cᶜ≤(T a).restrict Cᶜ) := by
  have hmeet (a b : UnitOddsRow) :
      ((T a⊓T b) univ).toReal=1-abs (a.val-b.val) := by
    have h := hT a b
    unfold overlapDistance at h
    rw [measure_univ,ENNReal.toReal_one] at h
    linarith
  have he : T oddsZero ⊓ T oddsOne=0 := by
    apply Measure.measure_univ_eq_zero.1
    have h := hmeet oddsZero oddsOne
    have hh : abs (oddsZero.val-oddsOne.val)=1 := by norm_num [oddsZero,oddsOne]
    rw [hh,sub_self] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).1 (by simpa using h)
  obtain ⟨C,hC,h0,h1⟩ : (T oddsZero).MutuallySingular (T oddsOne) :=
    Measure.mutuallySingular_iff_disjoint.2 (disjoint_iff.mpr he)
  have hcut (ζ : Measure Ω) [IsFiniteMeasure ζ] (hζ : ζ C=0) :
      ζ univ=ζ Cᶜ := by rw [←measure_add_measure_compl hC,hζ,zero_add]
  have hcut' (ζ : Measure Ω) [IsFiniteMeasure ζ] (hζ : ζ Cᶜ=0) :
      ζ univ=ζ C := by rw [←measure_add_measure_compl hC,hζ,add_zero]
  have hmass (x : UnitOddsRow) : (T x C).toReal=x.val ∧ (T x Cᶜ).toReal=1-x.val := by
    have hz : (T x ⊓ T oddsZero) C=0 :=
      le_antisymm (((inf_le_right : T x ⊓ T oddsZero≤T oddsZero) C).trans_eq h0) zero_le
    have hy : (T x ⊓ T oddsOne) Cᶜ=0 :=
      le_antisymm (((inf_le_right : T x ⊓ T oddsOne≤T oddsOne) Cᶜ).trans_eq h1) zero_le
    have hz' := hmeet x oddsZero
    rw [hcut _ hz] at hz'
    change ((T x ⊓ T oddsZero) Cᶜ).toReal = 1-abs (x.val-0) at hz'
    rw [sub_zero,abs_of_nonneg x.property.1] at hz'
    have hy' := hmeet x oddsOne
    rw [hcut' _ hy] at hy'
    change ((T x ⊓ T oddsOne) C).toReal = 1-abs (x.val-1) at hy'
    rw [abs_of_nonpos (sub_nonpos.mpr x.property.2)] at hy'
    have hzL := ENNReal.toReal_mono (measure_ne_top (T x) Cᶜ) ((inf_le_left : T x ⊓ T oddsZero≤T x) Cᶜ)
    have hyL := ENNReal.toReal_mono (measure_ne_top (T x) C) ((inf_le_left : T x ⊓ T oddsOne≤T x) C)
    have hs : (T x C).toReal+(T x Cᶜ).toReal=1 := by
      rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hC,measure_univ,ENNReal.toReal_one]
    constructor <;> linarith
  refine ⟨C,hC,hmass,?_⟩
  intro a b hab
  let u := T a ⊓ T b
  let _ : IsFiniteMeasure u := inferInstanceAs (IsFiniteMeasure (T a ⊓ T b))
  have hm : (u univ).toReal=1-(b.val-a.val) := by
    have hh := hmeet a b
    rwa [abs_of_nonpos (sub_nonpos.mpr hab),neg_sub] at hh
  have hsum : (u C).toReal+(u Cᶜ).toReal=(u univ).toReal := by
    rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),measure_add_measure_compl hC]
  have hl := ENNReal.toReal_mono (measure_ne_top (T a) C) ((inf_le_left : u≤T a) C)
  have hr := ENNReal.toReal_mono (measure_ne_top (T b) Cᶜ) ((inf_le_right : u≤T b) Cᶜ)
  have hl' : u C=T a C := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    linarith [(hmass a).1,(hmass b).2]
  have hr' : u Cᶜ=T b Cᶜ := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    linarith [(hmass a).1,(hmass b).2]
  have he₁ : u.restrict C=(T a).restrict C :=
    Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono subset_rfl inf_le_left)
      (by simpa only [Measure.restrict_apply_univ] using hl')
  have he₂ : u.restrict Cᶜ=(T b).restrict Cᶜ :=
    Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono subset_rfl inf_le_right)
      (by simpa only [Measure.restrict_apply_univ] using hr')
  exact ⟨he₁ ▸ Measure.restrict_mono subset_rfl (inf_le_right : u≤T b),
    he₂ ▸ Measure.restrict_mono subset_rfl (inf_le_left : u≤T a)⟩

#print axioms binary_isometry_aligned_cuts
theorem finite_real_scalar (α : ℝ≥0) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (C : Set Ω) :
    (α • μ).real C=(α:ℝ)*μ.real C := by
  simp only [measureReal_def,Measure.coe_nnreal_smul_apply,ENNReal.toReal_mul,ENNReal.coe_toReal]

noncomputable def oddsNumerator {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) (α : ℝ≥0) (x y : UnitOddsRow) : ℝ :=
    min ((α:ℝ)*x.val) y.val + min ((α:ℝ)*(1-x.val)) (1-y.val) -
      ((α • T x)⊓T y).real univ

theorem binary_weighted_gain_identity {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    (α : ℝ≥0) (x y : UnitOddsRow) :
    2*oddsNumerator T α x y =
      ((α • T x).toSignedMeasure-(T y).toSignedMeasure).totalVariation.real univ -
        (abs ((α:ℝ)*x.val-y.val)+abs ((α:ℝ)*(1-x.val)-(1-y.val))) := by
  let P := α • T x
  let Q := T y
  letI : IsFiniteMeasure P := by
    refine ⟨?_⟩
    rw [show P=α • T x from rfl,Measure.coe_nnreal_smul_apply,measure_univ,mul_one]
    exact ENNReal.coe_lt_top
  letI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (T y))
  have h := InvariantsAndUniversality.MeasureGeometry.finite_signed_diff_TV_add_meet P Q
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _,measure_ne_top _ _⟩),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top Q _)] at ht
  have hp : P.real univ=α := by rw [show P=α • T x from rfl,finite_real_scalar,measureReal_def,measure_univ,
    ENNReal.toReal_one,mul_one]
  have hq : Q.real univ=1 := by rw [measureReal_def,measure_univ,ENNReal.toReal_one]
  change (P.toSignedMeasure-Q.toSignedMeasure).totalVariation.real univ+
    ((P⊓Q).real univ+(P⊓Q).real univ)=P.real univ+Q.real univ at ht
  rw [hp,hq] at ht
  have abs_min (a b : ℝ) : abs (a-b)=a+b-2*min a b := by
    rcases le_total a b with hab|hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab),min_eq_left hab]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hba),min_eq_right hba]; ring
  change 2*(min ((α:ℝ)*x.val) y.val+min ((α:ℝ)*(1-x.val)) (1-y.val)-(P⊓Q).real univ) =
    (P.toSignedMeasure-Q.toSignedMeasure).totalVariation.real univ-_
  rw [abs_min,abs_min]
  nlinarith

theorem odds_scale_cut_homogeneity {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    {C : Set Ω} (hC : MeasurableSet C)
    (hmass : ∀ x,(T x C).toReal=x.val ∧ (T x Cᶜ).toReal=1-x.val)
    (α : ℝ≥0) (x y : UnitOddsRow) (hxy : (α:ℝ)*x.val=y.val)
    {D : Set Ω} (hD : MeasurableSet D) (hDC : D⊆C) :
    abs ((α:ℝ)*(T x).real D-(T y).real D) ≤ oddsNumerator T α x y := by
  let P := α • T x
  let Q := T y
  letI : IsFiniteMeasure P := by
    refine ⟨?_⟩
    rw [show P=α • T x from rfl,Measure.coe_nnreal_smul_apply,measure_univ,mul_one]
    exact ENNReal.coe_lt_top
  letI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (T y))
  let u := P⊓Q
  letI : IsFiniteMeasure u := inferInstanceAs (IsFiniteMeasure (P⊓Q))
  have hl : u≤P := inf_le_left
  have hr : u≤Q := inf_le_right
  have hPC : P.real C=y.val := by rw [show P=α • T x from rfl,finite_real_scalar,measureReal_def,(hmass x).1,hxy]
  have hQC : Q.real C=y.val := (hmass y).1
  have hPCc : P.real Cᶜ=(α:ℝ)*(1-x.val) := by
    rw [show P=α • T x from rfl,finite_real_scalar,measureReal_def,(hmass x).2]
  have hQCc : Q.real Cᶜ=1-y.val := (hmass y).2
  have hPL (A : Set Ω) : u.real A≤P.real A := ENNReal.toReal_mono (measure_ne_top _ _) (hl _)
  have hQL (A : Set Ω) : u.real A≤Q.real A := ENNReal.toReal_mono (measure_ne_top _ _) (hr _)
  have hu : u.real C+u.real Cᶜ=u.real univ := by
    rw [measureReal_def,measureReal_def,measureReal_def,←ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _),measure_add_measure_compl hC]
  have hmin : u.real Cᶜ≤min ((α:ℝ)*(1-x.val)) (1-y.val) := by
    rw [←hPCc,←hQCc]
    exact le_min (hPL _) (hQL _)
  have ha := hPL (C\D)
  have hb := hQL (C\D)
  rw [measureReal_sdiff hDC hD (measure_ne_top u _),measureReal_sdiff hDC hD (measure_ne_top P _),hPC] at ha
  rw [measureReal_sdiff hDC hD (measure_ne_top u _),measureReal_sdiff hDC hD (measure_ne_top Q _),hQC] at hb
  rw [←finite_real_scalar,show (α • T x).real D=P.real D from rfl]
  unfold oddsNumerator
  rw [hxy,min_self,show (((α • T x)⊓T y).real univ)=u.real univ from rfl,←hu]
  apply abs_le.mpr
  constructor
  · linarith [hPL D]
  · linarith [hQL D]

#print axioms binary_weighted_gain_identity
#print axioms odds_scale_cut_homogeneity

theorem scalar_nonnegative_word_bound (F H : ℝ→ℝ)
    (hH : ∀ t,0≤t → 0≤H t)
    (h : ∀ v t : ℝ, v∈Icc (0:ℝ) 1 → 0≤t →
      abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t)
    (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (L : List ℝ) (hL : ∀ t∈L,0≤t) :
    abs (Real.exp L.sum*F (u*Real.exp (-L.sum))-F u)≤
      Real.exp L.sum*(L.map H).sum := by
  induction L generalizing u with
  | nil => simp
  | cons t L ih =>
      have ht := hL t (by simp)
      have hL' : ∀ v∈L,0≤v := fun v hv => hL v (by simp [hv])
      have hs : 0≤L.sum := List.sum_nonneg hL'
      let v := u*Real.exp (-t)
      have hv : v∈Icc (0:ℝ) 1 := ⟨mul_nonneg hu.1 (Real.exp_nonneg _),by
        dsimp [v]
        exact (mul_le_mul_of_nonneg_right hu.2 (Real.exp_nonneg _)).trans
          (by rw [one_mul]; exact Real.exp_le_one_iff.2 (neg_nonpos.mpr ht))⟩
      have ha := ih v hv hL'
      have hb := h u t hu ht
      simp only [List.sum_cons,List.map_cons]
      have he : Real.exp (t+L.sum)*F (u*Real.exp (-(t+L.sum)))-F u =
          Real.exp t*(Real.exp L.sum*F (v*Real.exp (-L.sum))-F v)+
            (Real.exp t*F v-F u) := by
        rw [show -(t+L.sum)=-t+ -L.sum by ring,Real.exp_add,Real.exp_add,←mul_assoc]
        dsimp [v]
        ring
      rw [he]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (Real.exp_nonneg t)]
      calc
        _ ≤ Real.exp t*(Real.exp L.sum*(L.map H).sum)+H t :=
          add_le_add (mul_le_mul_of_nonneg_left ha (Real.exp_nonneg t)) hb
        _ ≤ Real.exp (t+L.sum)*(H t+(L.map H).sum) := by
          rw [mul_add,Real.exp_add,←mul_assoc,add_comm]
          apply add_le_add_left
          have H := Real.one_le_exp (add_nonneg ht hs)
          rw [Real.exp_add] at H
          exact le_mul_of_one_le_left (hH t ht) H

theorem scalar_signed_word_bound (F H : ℝ→ℝ)
    (hH : ∀ t,0≤t → 0≤H t) (hH0 : H 0=0)
    (h : ∀ v t : ℝ, v∈Icc (0:ℝ) 1 → 0≤t →
      abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t)
    {B : ℝ} (n : ℕ) (s : Fin n→Bool) (t : Fin n→ℝ) (ht : ∀ i,t i∈Icc (0:ℝ) B)
    (u : ℝ) (hu : u∈Icc (0:ℝ) 1)
    (w : ℝ) (hw₀ : 0≤w) (hw : w=∑ i, if s i then t i else -(t i)) :
    abs (Real.exp w*F (u*Real.exp (-w))-F u) ≤ Real.exp ((n:ℝ)*B)*(∑ i,H (t i)) := by
  let p (i : Fin n) := if s i then t i else 0
  let q (i : Fin n) := if s i then 0 else t i
  let P := (List.ofFn p).sum
  let Q := (List.ofFn q).sum
  have hp : ∀ k∈List.ofFn p,0≤k := by
    simp only [List.mem_ofFn]
    intro k hk
    obtain ⟨i,rfl⟩ := hk
    exact ite_nonneg (ht i).1 le_rfl
  have hq : ∀ k∈List.ofFn q,0≤k := by
    simp only [List.mem_ofFn]
    intro k hk
    obtain ⟨i,rfl⟩ := hk
    exact ite_nonneg le_rfl (ht i).1
  have hPQ : P=w+Q := by
    dsimp only [P,Q]
    rw [List.sum_ofFn,List.sum_ofFn,hw,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : s i <;> simp [p,q,hi]
  have hPB : P≤(n:ℝ)*B := by
    dsimp only [P]
    rw [List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin n,B := Finset.sum_le_sum (fun i _ => by
        unfold p
        split
        · exact (ht i).2
        · exact (ht i).1.trans (ht i).2)
      _ = _ := by simp [nsmul_eq_mul]
  let v := u*Real.exp (-w)
  have hv : v∈Icc (0:ℝ) 1 := ⟨mul_nonneg hu.1 (Real.exp_nonneg _),by
    exact (mul_le_mul_of_nonneg_right hu.2 (Real.exp_nonneg _)).trans
      (by rw [one_mul]; exact Real.exp_le_one_iff.2 (neg_nonpos.mpr hw₀))⟩
  have hP := scalar_nonnegative_word_bound F H hH h u hu (List.ofFn p) hp
  have hQ := scalar_nonnegative_word_bound F H hH h v hv (List.ofFn q) hq
  change abs (Real.exp P*F (u*Real.exp (-P))-F u) ≤ Real.exp P*((List.ofFn p).map H).sum at hP
  change abs (Real.exp Q*F (v*Real.exp (-Q))-F v) ≤ Real.exp Q*((List.ofFn q).map H).sum at hQ
  have he : v*Real.exp (-Q)=u*Real.exp (-P) := by rw [hPQ,neg_add,Real.exp_add]; exact mul_assoc _ _ _
  rw [he] at hQ
  have hV : Real.exp w * Real.exp Q = Real.exp P := by rw [←Real.exp_add,←hPQ]
  have he' : Real.exp w*F v-F u =
      (Real.exp P*F (u*Real.exp (-P))-F u) -
        Real.exp w*(Real.exp Q*F (u*Real.exp (-P))-F v) := by
    rw [mul_sub,←mul_assoc,hV]
    ring
  change abs (Real.exp w*F v-F u)≤_
  rw [he']
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_of_nonneg (Real.exp_nonneg w)]
  have T : ((List.ofFn p).map H).sum+((List.ofFn q).map H).sum=∑ i,H (t i) := by
    rw [List.map_ofFn,List.map_ofFn,List.sum_ofFn,List.sum_ofFn,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : s i <;> simp [p,q,hi,hH0]
  calc
    _ ≤ Real.exp P*((List.ofFn p).map H).sum + Real.exp w*(Real.exp Q*((List.ofFn q).map H).sum) :=
      add_le_add hP (mul_le_mul_of_nonneg_left hQ (Real.exp_nonneg _))
    _ = Real.exp P*(∑ i,H (t i)) := by rw [←mul_assoc,hV,←mul_add,T]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hPB)
      (Finset.sum_nonneg fun i _ => hH _ (ht i).1)

#print axioms scalar_nonnegative_word_bound
#print axioms scalar_signed_word_bound

theorem scalar_local_dilation_to_global_affinity (F : ℝ→ℝ)
    (hF₀ : F 0=0) {B d : ℝ} (hB : 0<B) (hd : 0≤d)
    (h : ∀ v t : ℝ,v∈Icc (0:ℝ) 1 → t∈Icc (0:ℝ) B →
      abs (Real.exp t*F (v*Real.exp (-t))-F v)≤d) :
    ∀ v∈Icc (0:ℝ) 1,abs (F v-v*F 1)≤d/(1-Real.exp (-B)) := by
  let c := Real.exp (-B)
  have hc₀ : 0<c := Real.exp_pos _
  have hc₁ : c<1 := Real.exp_lt_one_iff.mpr (by linarith)
  let K := d/(1-c)
  have hK : 0≤K := div_nonneg hd (by linarith)
  have hKd : d≤K := by
    apply (le_div_iff₀ (by linarith : 0<1-c)).2
    nlinarith
  have hKin : d+c*K=K := by
    have H : K*(1-c)=d := div_mul_cancel₀ d (by linarith)
    linarith [H,mul_comm K c]
  let A (r : ℝ) := abs (F (Real.exp (-r))-Real.exp (-r)*F 1)
  have hnorm (r : ℝ) (hr : 0≤r) : Real.exp (-r)∈Icc (0:ℝ) 1 :=
    ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)⟩
  have hinv (r : ℝ) : Real.exp (-r)*Real.exp r=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hsmall (r : ℝ) (hr : r∈Icc (0:ℝ) B) : A r≤d := by
    have he : A r=Real.exp (-r)*abs (Real.exp r*F (Real.exp (-r))-F 1) := by
      rw [←abs_of_nonneg (Real.exp_nonneg (-r)),←abs_mul]
      rw [abs_of_nonneg (Real.exp_nonneg _),mul_sub,←mul_assoc,hinv,one_mul]
    have hh := h 1 r ⟨zero_le_one,le_rfl⟩ hr
    rw [one_mul] at hh
    rw [he]
    exact (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnorm r hr.1).2 hd)
  have hstep (r : ℝ) (hr : B≤r) : A r≤c*d+c*A (r-B) := by
    let v := Real.exp (-(r-B))
    have hv : v∈Icc (0:ℝ) 1 := hnorm _ (sub_nonneg.mpr hr)
    have hv' : v*c=Real.exp (-r) := by
      dsimp [v,c]
      rw [←Real.exp_add,show -(r-B)+ -B = -r by ring]
    have hm := h v B hv ⟨hB.le,le_rfl⟩
    change abs (Real.exp B*F (v*c)-F v)≤d at hm
    have he1 : F (Real.exp (-r))-Real.exp (-r)*F 1 =
        c*(Real.exp B *F (v*c)-F v) + c*(F v-v*F 1) := by
      rw [mul_sub,←mul_assoc,show c*Real.exp B=1 from hinv B,one_mul,hv',mul_sub]
      rw [←mul_assoc c v,show c*v=Real.exp (-r) by rw [mul_comm,hv']]
      ring
    unfold A
    rw [he1]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hc₀.le]
    exact add_le_add (mul_le_mul_of_nonneg_left hm hc₀.le) le_rfl
  have hans (n : ℕ) (r : ℝ) (hr : 0≤r) (hb : r≤((n:ℝ)+1)*B) : A r≤K := by
    induction n generalizing r with
    | zero =>
        have hh : r≤B := by simpa using hb
        exact (hsmall r ⟨hr,hh⟩).trans hKd
    | succ n ih =>
        by_cases hh : r≤B
        · exact (hsmall r ⟨hr,hh⟩).trans hKd
        · have hb' : r-B≤((n:ℝ)+1)*B := by
            rw [Nat.cast_succ] at hb
            linarith
          calc
            _ ≤ c*d+c*A (r-B) := hstep r (le_of_not_ge hh)
            _ ≤ d+c*K := add_le_add (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right hc₁.le hd)
              (mul_le_mul_of_nonneg_left (ih _ (by linarith) hb') hc₀.le)
            _ = K := hKin
  intro v hv
  by_cases hzero : v=0
  · rw [hzero,hF₀,zero_mul,sub_self,abs_zero]
    exact hK
  · have hvp : 0<v := lt_of_le_of_ne hv.1 (Ne.symm hzero)
    let r := -Real.log v
    have hr : 0≤r := neg_nonneg.mpr (Real.log_nonpos hv.1 hv.2)
    have he : Real.exp (-r)=v := by dsimp [r]; rw [neg_neg,Real.exp_log hvp]
    obtain ⟨n,hn⟩ := exists_nat_gt (r/B)
    have hnr : r≤((n:ℝ)+1)*B := by
      have H := (div_lt_iff₀ hB).1 hn
      linarith
    have H := hans n r hr hnr
    change abs (F (Real.exp (-r))-Real.exp (-r)*F 1)≤_ at H
    rwa [he] at H

#print axioms scalar_local_dilation_to_global_affinity

open InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem count_expectation_finite_signed_path (σ : Measure ℝ) {n : ℕ}
    (q : Measure (PhysicalSignedPath n)) (M : ℝ≥0∞) (hcnt : signedPathCounts q≤M • σ)
    (H : ℝ→ℝ) (hm : Measurable H) :
    (∫⁻ x,∑ i : Fin n, ENNReal.ofReal (H ((x i).2)) ∂q)≤
      M * ∫⁻ t, ENNReal.ofReal (H t) ∂σ := by
  have hH : Measurable (fun t => ENNReal.ofReal (H t)) := ENNReal.measurable_ofReal.comp hm
  have hent (i : Fin n) : Measurable (fun x : PhysicalSignedPath n => ENNReal.ofReal (H (x i).2)) :=
    hH.comp (measurable_snd.comp (measurable_pi_apply i))
  rw [lintegral_finsetSum _ (fun j _ => hent j)]
  calc
    _ = ∑ i : Fin n, ∫⁻ t,ENNReal.ofReal (H t) ∂(q.map (fun x => (x i).2)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hin : Measurable (fun x : PhysicalSignedPath n => (x i).2) :=
        measurable_snd.comp (measurable_pi_apply i)
      rw [lintegral_map hH hin]
    _ = ∫⁻ t, ENNReal.ofReal (H t) ∂signedPathCounts q := (lintegral_finsetSum_measure ..).symm
    _ ≤ ∫⁻ t, ENNReal.ofReal (H t) ∂(M • σ) := lintegral_mono' hcnt le_rfl
    _ = _ := by rw [lintegral_smul_measure,smul_eq_mul]

theorem uniformly_exact_physical_paths_force_scalar_affinity
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B : ℝ} (hB : 0<B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) {M : ℝ≥0∞} (hM : M≠∞)
    (hp : ∀ w∈Icc (0:ℝ) B, ∃ (n : ℕ) (p : Measure (PhysicalSignedPath n)),
      IsProbabilityMeasure p ∧ signedPathCounts p≤M • σ ∧ ∀ᵐ x ∂p,signedPathValue x=w)
    (F H : ℝ→ℝ) (hF₀ : F 0=0) (hH : ∀ t,0≤t →0≤H t) (hH₀ : H 0=0) (hHm : Measurable H)
    {ε : ℝ} (hε : 0≤ε) (hbudget : (∫⁻ t,ENNReal.ofReal (H t) ∂σ)≤ENNReal.ofReal ε)
    (h : ∀ v t : ℝ,v∈Icc (0:ℝ) 1 → 0≤t →
      abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t) :
    ∀ v∈Icc (0:ℝ) 1, abs (F v-v*F 1)≤
      Real.exp (M.toReal*B)*M.toReal*ε/(1-Real.exp (-B)) := by
  let C := Real.exp (M.toReal*B)
  have hC : 0≤C := Real.exp_nonneg _
  have he : 0≤C*M.toReal*ε := by positivity
  apply scalar_local_dilation_to_global_affinity F hF₀ hB he
  intro u w hu hw
  obtain ⟨n,p,hprob,hcap,hp⟩ := hp w hw
  letI : IsProbabilityMeasure p := hprob
  have hcol (i : Fin n) : p.map (fun x => (x i).2)≤signedPathCounts p := by
    unfold signedPathCounts
    apply Measure.le_iff.2
    intro A _
    rw [Measure.finsetSum_apply]
    exact Finset.single_le_sum (f:=fun j : Fin n => (p.map (fun x => (x j).2)) A)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  have hplain : ∀ᵐ x ∂p,∀ i : Fin n,(x i).2∈Icc (0:ℝ) B := by
    apply ae_all_iff.2
    intro i
    have hr : Measurable (fun x : PhysicalSignedPath n => (x i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    apply (ae_map_iff hr.aemeasurable measurableSet_Icc).1
    rw [ae_iff]
    change p.map (fun x : PhysicalSignedPath n => (x i).2) (Icc 0 B)ᶜ=0
    exact le_antisymm (((hcol i).trans hcap) _ |>.trans_eq (by
      rw [Measure.smul_apply,smul_eq_mul,hσ,mul_zero])) zero_le
  have hlen : signedPathCounts p univ=↑n := by
    rw [signedPathCounts,Measure.finsetSum_apply]
    have hh (i : Fin n) : p.map (fun x : PhysicalSignedPath n => (x i).2) univ=1 := by
      have hin : Measurable (fun x : PhysicalSignedPath n => (x i).2) :=
        measurable_snd.comp (measurable_pi_apply i)
      rw [Measure.map_apply hin MeasurableSet.univ,preimage_univ,measure_univ]
    simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one]
  have hlenM : (n:ℝ)≤M.toReal := by
    have hq := hcap univ
    rw [hlen,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at hq
    exact (ENNReal.toReal_natCast n) ▸ ENNReal.toReal_mono hM hq
  have hC' : Real.exp ((n:ℝ)*B)≤C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlenM hB.le)
  let L := abs (Real.exp w*F (u*Real.exp (-w))-F u)
  have hbound : ENNReal.ofReal L ≤
      ENNReal.ofReal C*(∫⁻ x,∑ i : Fin n,ENNReal.ofReal (H ((x i).2)) ∂p) := by
    rw [←mul_one (ENNReal.ofReal L),←measure_univ (μ:=p),←lintegral_const,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hplain,hp] with x hx hxe
    have H := scalar_signed_word_bound F H hH hH₀ h n (fun i => (x i).1) (fun i => (x i).2)
      hx u hu w hw.1 hxe.symm
    have hg := H.trans (mul_le_mul_of_nonneg_right hC' (Finset.sum_nonneg fun i _ => hH _ (hx i).1))
    exact (ENNReal.ofReal_le_ofReal hg).trans_eq (by
      rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_sum_of_nonneg (fun i _ => hH _ (hx i).1)])
  apply (ENNReal.ofReal_le_ofReal_iff he).1
  apply hbound.trans
  have hm := count_expectation_finite_signed_path σ p M hcap H hHm
  have hmul := hm.trans (mul_le_mul_right hbudget M)
  rw [←ENNReal.ofReal_toReal hM,←ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hmul
  exact (mul_le_mul_right hmul (ENNReal.ofReal C)).trans_eq (by
    rw [←ENNReal.ofReal_mul hC,mul_assoc])

#print axioms uniformly_exact_physical_paths_force_scalar_affinity

def oddsClip (v : ℝ) : UnitOddsRow :=
  ⟨max 0 (min v 1),le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

theorem oddsClip_eq (v : UnitOddsRow) : oddsClip v.val=v := by
  apply Subtype.ext
  simp [oddsClip,min_eq_left v.property.2,max_eq_right v.property.1]

def oddsReflect (v : UnitOddsRow) : UnitOddsRow :=
  ⟨1-v.val,sub_nonneg.mpr v.property.2,sub_le_self _ v.property.1⟩

theorem oddsReflect_involution (v : UnitOddsRow) : oddsReflect (oddsReflect v)=v := by
  apply Subtype.ext
  simp [oddsReflect]

noncomputable def physicalOddsWeight (t : ℝ) : ℝ≥0 := ⟨Real.exp t,Real.exp_nonneg _⟩

theorem exact_transport_forces_aligned_binary_affinity
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B : ℝ} (hB : 0<B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) {M : ℝ≥0∞} (hM : M≠∞)
    (hp : ∀ w∈Icc (0:ℝ) B, ∃ (n : ℕ) (p : Measure (PhysicalSignedPath n)),
      IsProbabilityMeasure p ∧ signedPathCounts p≤M • σ ∧ ∀ᵐ x ∂p,signedPathValue x=w)
    {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    (hT : ∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val))
    (H : ℝ→ℝ) (hH : ∀ t,0≤t →0≤H t) (hH₀ : H 0=0) (hHm : Measurable H)
    {ε : ℝ} (hε : 0≤ε) (hbudget : (∫⁻ t,ENNReal.ofReal (H t) ∂σ)≤ENNReal.ofReal ε)
    (hMajor : ∀ t : ℝ,0≤t → ∀ x y, oddsNumerator T (physicalOddsWeight t) x y≤H t) :
    ∀ (v : UnitOddsRow) (A : Set Ω), MeasurableSet A →
      abs ((T v).real A-(v.val*(T oddsOne).real A+(1-v.val)*(T oddsZero).real A))≤
        2*(Real.exp (M.toReal*B)*M.toReal*ε/(1-Real.exp (-B))) := by
  obtain ⟨C,hC,hmass,-⟩ := binary_isometry_aligned_cuts T hT
  let K := Real.exp (M.toReal*B)*M.toReal*ε/(1-Real.exp (-B))
  have hfix (U : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (U x)]
      (S : Set Ω) (hS : MeasurableSet S)
      (hmass' : ∀ x,(U x S).toReal=x.val ∧ (U x Sᶜ).toReal=1-x.val)
      (hMajor' : ∀ t : ℝ,0≤t → ∀ x y,oddsNumerator U (physicalOddsWeight t) x y≤H t)
      {D : Set Ω} (hD : MeasurableSet D) (hDS : D⊆S) (v : UnitOddsRow) :
      abs ((U v).real D-v.val*(U oddsOne).real D)≤K := by
    let F (v : ℝ) := (U (oddsClip v)).real D
    have F0 : F 0=0 := by
      change (U (oddsClip 0)).real D=0
      rw [show oddsClip 0=oddsZero from oddsClip_eq oddsZero]
      exact le_antisymm ((measureReal_mono hDS).trans_eq (hmass' oddsZero).1) measureReal_nonneg
    have hh (v t : ℝ) (hv : v∈Icc (0:ℝ) 1) (ht : 0≤t) :
        abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t := by
      let y : UnitOddsRow := ⟨v,hv⟩
      have hxv : v*Real.exp (-t)∈Icc (0:ℝ) 1 := ⟨mul_nonneg hv.1 (Real.exp_nonneg _),by
        exact (mul_le_mul_of_nonneg_right hv.2 (Real.exp_nonneg _)).trans
          (by rw [one_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))⟩
      let x : UnitOddsRow := ⟨v*Real.exp (-t),hxv⟩
      have hxy : ((physicalOddsWeight t:ℝ≥0):ℝ)*x.val=y.val := by
        change Real.exp t*(v*Real.exp (-t))=v
        rw [mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      change abs (Real.exp t*(U (oddsClip x.val)).real D-(U (oddsClip y.val)).real D)≤H t
      rw [oddsClip_eq x,oddsClip_eq y]
      exact (odds_scale_cut_homogeneity U hS hmass' _ x y hxy hD hDS).trans (hMajor' t ht x y)
    have hv := uniformly_exact_physical_paths_force_scalar_affinity σ hB hσ hM hp
      F H F0 hH hH₀ hHm hε hbudget hh v.val v.property
    change abs ((U (oddsClip v.val)).real D-v.val*(U (oddsClip oddsOne.val)).real D)≤K at hv
    rwa [oddsClip_eq v,oddsClip_eq oddsOne] at hv
  intro v A hA
  let U (x : UnitOddsRow) := T (oddsReflect x)
  haveI (x : UnitOddsRow) : IsProbabilityMeasure (U x) := inferInstanceAs (IsProbabilityMeasure (T (oddsReflect x)))
  have hmass' (x : UnitOddsRow) : (U x Cᶜ).toReal=x.val ∧ (U x (Cᶜ)ᶜ).toReal=1-x.val := by
    rw [compl_compl]
    refine ⟨?_,(hmass (oddsReflect x)).1⟩
    change (T (oddsReflect x) Cᶜ).toReal=x.val
    rw [(hmass (oddsReflect x)).2]
    simp [oddsReflect]
  have hmajor' (t : ℝ) (ht : 0≤t) (x y : UnitOddsRow) :
      oddsNumerator U (physicalOddsWeight t) x y≤H t := by
    have hh := hMajor t ht (oddsReflect x) (oddsReflect y)
    unfold oddsNumerator at hh ⊢
    simp only [oddsReflect,sub_sub_cancel] at hh
    rw [add_comm (min _ _) (min _ _)]
    exact hh
  have h1 := hfix T C hC hmass hMajor (hA.inter hC) inter_subset_right v
  have h2 := hfix U Cᶜ hC.compl hmass' hmajor' (hA.inter hC.compl) inter_subset_right (oddsReflect v)
  change abs ((T (oddsReflect (oddsReflect v))).real (A∩Cᶜ) -
    (1-v.val)*(T (oddsReflect oddsOne)).real (A∩Cᶜ))≤K at h2
  rw [oddsReflect_involution,show oddsReflect oddsOne=oddsZero by apply Subtype.ext; simp [oddsReflect,oddsOne,oddsZero]] at h2
  have hzero (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) (hs : μ.real S=0)
      {D : Set Ω} (hDS : D⊆S) : μ.real D=0 :=
    le_antisymm ((measureReal_mono hDS).trans_eq hs) measureReal_nonneg
  have h1zero := hzero (T oddsOne) Cᶜ (by simpa [measureReal_def,oddsOne] using (hmass oddsOne).2)
    (inter_subset_right : A∩Cᶜ⊆Cᶜ)
  have h0zero := hzero (T oddsZero) C (hmass oddsZero).1 (inter_subset_right : A∩C⊆C)
  have hsplit (μ : Measure Ω) [IsFiniteMeasure μ] : μ.real A=μ.real (A∩C)+μ.real (A∩Cᶜ) := by
    rw [←measureReal_union (disjoint_left.mpr (fun x hx hx' => hx'.2 hx.2)) (hA.inter hC.compl),
      ←inter_union_distrib_left,union_compl_self,inter_univ]
  rw [hsplit (T v),hsplit (T oddsOne),hsplit (T oddsZero),h1zero,h0zero,add_zero,zero_add]
  rw [show (T v).real (A∩C)+(T v).real (A∩Cᶜ) -
    (v.val*(T oddsOne).real (A∩C)+(1-v.val)*(T oddsZero).real (A∩Cᶜ)) =
    ((T v).real (A∩C)-v.val*(T oddsOne).real (A∩C))+
      ((T v).real (A∩Cᶜ)-(1-v.val)*(T oddsZero).real (A∩Cᶜ)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

#print axioms exact_transport_forces_aligned_binary_affinity

theorem finite_meet_is_exact_cut {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∀ D : Set Ω, MeasurableSet D → (μ⊓ν).real univ≤μ.real D+ν.real Dᶜ) ∧
      ∃ D : Set Ω, MeasurableSet D ∧ (μ⊓ν).real univ=μ.real D+ν.real Dᶜ := by
  let u := μ⊓ν
  letI : IsFiniteMeasure u := inferInstanceAs (IsFiniteMeasure (μ⊓ν))
  have hcs (D : Set Ω) (hD : MeasurableSet D) : u.real univ=u.real D+u.real Dᶜ := by
    rw [measureReal_def,measureReal_def,measureReal_def,←ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _),measure_add_measure_compl hD]
  constructor
  · intro D hD
    rw [hcs D hD]
    exact add_le_add (ENNReal.toReal_mono (measure_ne_top μ D) ((inf_le_left : u≤μ) D))
      (ENNReal.toReal_mono (measure_ne_top ν Dᶜ) ((inf_le_right : u≤ν) Dᶜ))
  · obtain ⟨D,hD,hl,hr⟩ := InvariantsAndUniversality.MeasureGeometry.finite_measure_meet_residuals_singular μ ν
    refine ⟨D,hD,?_⟩
    have hm : (μ-u)+u=μ := Measure.sub_add_cancel_of_le inf_le_left
    have hn : (ν-u)+u=ν := Measure.sub_add_cancel_of_le inf_le_right
    have h0 : μ D=u D := by
      have h := congrArg (fun η : Measure Ω => η D) hm
      rw [Measure.add_apply,hl,zero_add] at h
      exact h.symm
    have h1 : ν Dᶜ=u Dᶜ := by
      have h := congrArg (fun η : Measure Ω => η Dᶜ) hn
      rw [Measure.add_apply,hr,zero_add] at h
      exact h.symm
    rw [hcs D hD,measureReal_def,measureReal_def,measureReal_def,measureReal_def,h0,h1]

theorem finite_meet_scaling_increase {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (a b : ℝ≥0) (h : a≤b) :
    0≤((b • μ)⊓ν).real univ-((a • μ)⊓ν).real univ ∧
      ((b • μ)⊓ν).real univ-((a • μ)⊓ν).real univ≤(b:ℝ)-(a:ℝ) := by
  have fa (a : ℝ≥0) : IsFiniteMeasure (a • μ) := ⟨by
    rw [Measure.coe_nnreal_smul_apply,measure_univ,mul_one]
    exact ENNReal.coe_lt_top⟩
  letI := fa a
  letI := fa b
  constructor
  · apply sub_nonneg.mpr
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have hh : a • μ≤b • μ := fun A => mul_le_mul_left (ENNReal.coe_le_coe.mpr h) _
    exact (inf_le_inf_right ν hh) univ
  · obtain ⟨D,hD,hDa⟩ := (finite_meet_is_exact_cut (a • μ) ν).2
    have hDb := (finite_meet_is_exact_cut (b • μ) ν).1 D hD
    rw [finite_real_scalar] at hDa hDb
    have hle := measureReal_mono (μ:=μ) (subset_univ D)
    rw [measureReal_def μ univ,measure_univ,ENNReal.toReal_one] at hle
    nlinarith [NNReal.coe_le_coe.mpr h, measureReal_nonneg (μ:=μ) (s:=D)]

theorem pair_odds_bounds {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    {C : Set Ω} (hC : MeasurableSet C)
    (hmass : ∀ x,(T x C).toReal=x.val ∧ (T x Cᶜ).toReal=1-x.val)
    (a : ℝ≥0) (x y : UnitOddsRow) : 0≤oddsNumerator T a x y ∧ oddsNumerator T a x y≤1 := by
  let P := a • T x
  let u := P⊓T y
  letI : IsFiniteMeasure P := ⟨by
    rw [show P=a • T x from rfl,Measure.coe_nnreal_smul_apply,measure_univ,mul_one]
    exact ENNReal.coe_lt_top⟩
  letI : IsFiniteMeasure u := inferInstanceAs (IsFiniteMeasure (P⊓T y))
  have hsum : u.real univ=u.real C+u.real Cᶜ := by
    rw [measureReal_def,measureReal_def,measureReal_def,←ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _),measure_add_measure_compl hC]
  have h1 (A : Set Ω) : u.real A≤P.real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((inf_le_left : u≤P) A)
  have h2 (A : Set Ω) : u.real A≤(T y).real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((inf_le_right : u≤T y) A)
  have hmin :
      u.real C≤min ((a:ℝ)*x.val) y.val ∧
      u.real Cᶜ≤min ((a:ℝ)*(1-x.val)) (1-y.val) := by
    constructor
    · have ha := h1 C
      have hb := h2 C
      rw [show P=a • T x from rfl,finite_real_scalar,show (T x).real C=x.val from (hmass x).1] at ha
      rw [show (T y).real C=y.val from (hmass y).1] at hb
      exact le_min ha hb
    · have ha := h1 Cᶜ
      have hb := h2 Cᶜ
      rw [show P=a • T x from rfl,finite_real_scalar,show (T x).real Cᶜ=1-x.val from (hmass x).2] at ha
      rw [show (T y).real Cᶜ=1-y.val from (hmass y).2] at hb
      exact le_min ha hb
  change 0≤min ((a:ℝ)*x.val) y.val+min ((a:ℝ)*(1-x.val)) (1-y.val)-u.real univ ∧
    min ((a:ℝ)*x.val) y.val+min ((a:ℝ)*(1-x.val)) (1-y.val)-u.real univ≤1
  constructor
  · rw [hsum]
    linarith [hmin.1,hmin.2]
  · linarith [min_le_right ((a:ℝ)*x.val) y.val,min_le_right ((a:ℝ)*(1-x.val)) (1-y.val),
      measureReal_nonneg (μ:=u) (s:=univ)]

theorem pair_odds_change {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    (a b : ℝ≥0) (x y : UnitOddsRow) :
    abs (oddsNumerator T a x y-oddsNumerator T b x y)≤abs ((a:ℝ)-(b:ℝ)) := by
  have hle (a b : ℝ≥0) (hab : a≤b) :
      abs (oddsNumerator T a x y-oddsNumerator T b x y)≤(b:ℝ)-(a:ℝ) := by
    have hab' : (a:ℝ)≤(b:ℝ) := NNReal.coe_le_coe.mpr hab
    have hm (s v : ℝ) (hs : 0≤s) :
      0≤min ((b:ℝ)*s) v-min ((a:ℝ)*s) v ∧
        min ((b:ℝ)*s) v-min ((a:ℝ)*s) v≤((b:ℝ)-(a:ℝ))*s := by
      have hle := mul_le_mul_of_nonneg_right hab' hs
      constructor
      · exact sub_nonneg.mpr (min_le_min_right _ hle)
      · by_cases h : (a:ℝ)*s≤v
        · rw [min_eq_left h]
          linarith [min_le_left ((b:ℝ)*s) v]
        · rw [min_eq_right (le_of_not_ge h)]
          linarith [min_le_right ((b:ℝ)*s) v,mul_nonneg (sub_nonneg.mpr hab') hs]
    have h1 := hm x.val y.val x.property.1
    have h2 := hm (1-x.val) (1-y.val) (sub_nonneg.mpr x.property.2)
    have H := finite_meet_scaling_increase (T x) (T y) a b hab
    unfold oddsNumerator
    apply abs_le.mpr
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,H.1,H.2]
  rcases le_total a b with h|h
  · simpa only [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h)),neg_sub] using hle a b h
  · rw [abs_sub_comm (oddsNumerator T a x y),abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
    exact hle b a h

noncomputable def maxOddsNumerator {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) (a : ℝ≥0) : ℝ :=
    sSup (range (fun z : UnitOddsRow×UnitOddsRow => oddsNumerator T a z.1 z.2))

theorem measurable_maxOddsNumerator {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    {C : Set Ω} (hC : MeasurableSet C)
    (hmass : ∀ x,(T x C).toReal=x.val ∧ (T x Cᶜ).toReal=1-x.val) :
    Measurable (maxOddsNumerator T) := by
  have hb (a : ℝ≥0) : BddAbove (range (fun z : UnitOddsRow×UnitOddsRow => oddsNumerator T a z.1 z.2)) :=
    ⟨1,fun z ⟨i,hz⟩ => hz ▸ (pair_odds_bounds T hC hmass a i.1 i.2).2⟩
  have hmono (a b : ℝ≥0) : maxOddsNumerator T a≤maxOddsNumerator T b+abs ((a:ℝ)-(b:ℝ)) := by
    apply csSup_le (range_nonempty _)
    rintro n ⟨z,rfl⟩
    have h₁ := (abs_le.mp (pair_odds_change T a b z.1 z.2)).2
    have h₂ : oddsNumerator T b z.1 z.2≤maxOddsNumerator T b :=
      le_csSup (hb b) (mem_range_self z)
    linarith
  have hl : LipschitzWith 1 (maxOddsNumerator T) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq,NNReal.dist_eq,abs_le]
    simp only [NNReal.coe_one,one_mul]
    constructor
    · have H := hmono b a
      rw [abs_sub_comm] at H
      linarith
    · linarith [hmono a b]
  exact hl.continuous.measurable

#print axioms measurable_maxOddsNumerator

noncomputable def binaryOddsWorstGain {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) (t : ℝ) : ℝ :=
    maxOddsNumerator T (physicalOddsWeight t)/(1+Real.exp t)

theorem binaryOddsWorstGain_eq_sup_pairs {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    {C : Set Ω} (hC : MeasurableSet C)
    (hmass : ∀ x,(T x C).toReal=x.val ∧ (T x Cᶜ).toReal=1-x.val) (t : ℝ) :
    binaryOddsWorstGain T t=sSup (range fun z : UnitOddsRow×UnitOddsRow =>
      oddsNumerator T (physicalOddsWeight t) z.1 z.2/(1+Real.exp t)) := by
  let a := physicalOddsWeight t
  let d := 1+Real.exp t
  have hd : 0<d := by dsimp [d]; positivity
  let G := range (fun z : UnitOddsRow×UnitOddsRow => oddsNumerator T a z.1 z.2)
  let Q := range (fun z : UnitOddsRow×UnitOddsRow => oddsNumerator T a z.1 z.2/d)
  have hG : BddAbove G := ⟨1,fun n ⟨z,hz⟩ => hz ▸ (pair_odds_bounds T hC hmass a z.1 z.2).2⟩
  have hQ : BddAbove Q := ⟨1/d,fun _ ⟨z,hz⟩ => hz ▸
    div_le_div_of_nonneg_right (pair_odds_bounds T hC hmass a z.1 z.2).2 hd.le⟩
  change sSup G/d=sSup Q
  apply le_antisymm
  · apply (div_le_iff₀ hd).2
    apply csSup_le (range_nonempty _)
    rintro _ ⟨z,rfl⟩
    exact (div_le_iff₀ hd).1 (le_csSup hQ (mem_range_self z))
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨z,rfl⟩
    exact div_le_div_of_nonneg_right (le_csSup hG (mem_range_self z)) hd.le

theorem maxOddsNumerator_at_one {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    (hT : ∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val)) :
    maxOddsNumerator T 1=0 := by
  have h (z : UnitOddsRow×UnitOddsRow) : oddsNumerator T 1 z.1 z.2=0 := by
    obtain ⟨x,y⟩ := z
    have hh := hT x y
    rw [overlapDistance,measure_univ,ENNReal.toReal_one] at hh
    unfold oddsNumerator
    rw [one_smul,NNReal.coe_one,one_mul,one_mul,measureReal_def]
    rcases le_total x.val y.val with h|h
    · rw [min_eq_left h,min_eq_right (by linarith),abs_of_nonpos (sub_nonpos.mpr h)] at *
      linarith
    · rw [min_eq_right h,min_eq_left (by linarith),abs_of_nonneg (sub_nonneg.mpr h)] at *
      linarith
  have he : range (fun z : UnitOddsRow×UnitOddsRow => oddsNumerator T 1 z.1 z.2)={0} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact mem_singleton_iff.2 (h z)
    · intro hx
      exact ⟨(oddsZero,oddsZero),(h _).trans (mem_singleton_iff.1 hx).symm⟩
  rw [maxOddsNumerator,he,csSup_singleton]

theorem probability_distance_from_real_events {Ω : Type*} [MeasurableSpace Ω]
    (p q : Measure Ω) [IsProbabilityMeasure p] [IsProbabilityMeasure q] (K : ℝ)
    (h : ∀ A : Set Ω, MeasurableSet A → abs (p.real A-q.real A)≤K) :
    overlapDistance p q≤K := by
  obtain ⟨D,hD,hp⟩ := (finite_meet_is_exact_cut p q).2
  have hq : q.real D+q.real Dᶜ=1 := by
    rw [measureReal_def,measureReal_def,←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hD,measure_univ,ENNReal.toReal_one]
  have hv := h D hD
  rw [overlapDistance,measure_univ,ENNReal.toReal_one,←measureReal_def,hp]
  linarith [(abs_le.mp hv).1]

def oddsAffinePlusWeight (v : UnitOddsRow) : ℝ≥0 := ⟨v.val,v.property.1⟩

def oddsAffineMinusWeight (v : UnitOddsRow) : ℝ≥0 := ⟨1-v.val,sub_nonneg.mpr v.property.2⟩

noncomputable def binaryAffineEndpointMixture {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) (v : UnitOddsRow) : Measure Ω :=
  oddsAffinePlusWeight v • T oddsOne + oddsAffineMinusWeight v • T oddsZero

theorem binaryAffineEndpointMixture_probability {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)] (v : UnitOddsRow) :
    IsProbabilityMeasure (binaryAffineEndpointMixture T v) := ⟨by
  unfold binaryAffineEndpointMixture
  rw [Measure.add_apply,Measure.coe_nnreal_smul_apply,Measure.coe_nnreal_smul_apply,
    measure_univ,measure_univ,mul_one,mul_one,←ENNReal.coe_add]
  apply ENNReal.coe_eq_one.2
  apply Subtype.ext
  change v.val+(1-v.val)=1
  ring⟩

theorem ac_coupling_gives_actual_binary_linear_stability
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B : ℝ} (hB : 0<B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hac : HasNonzeroACSignedCoupling σ) :
    ∃ K : ℝ, 0≤K ∧ ∀ (Ω : Type*) [MeasurableSpace Ω]
      (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)],
      (∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val)) →
      ∀ ε : ℝ, 0≤ε → (∫⁻ t,ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ)≤ENNReal.ofReal ε →
      ∀ v : UnitOddsRow,overlapDistance (T v) (binaryAffineEndpointMixture T v)≤K*ε := by
  obtain ⟨M,hM,h⟩ := ac_signed_coupling_bounded_exact_paths σ B hB.le hac
  let D := 1+Real.exp B
  have hD : 0≤D := by dsimp [D]; positivity
  have hdpos : 0<1-Real.exp (-B) := sub_pos.2 (Real.exp_lt_one_iff.mpr (by linarith))
  let K := 2*Real.exp (M.toReal*B)*M.toReal*D/(1-Real.exp (-B))
  refine ⟨K,by positivity,?_⟩
  intro Ω _ T _ hT ε hε htest v
  obtain ⟨C,hC,hmass,-⟩ := binary_isometry_aligned_cuts T hT
  let H (t : ℝ) := maxOddsNumerator T (physicalOddsWeight t)
  have major (t : ℝ) (x y : UnitOddsRow) :
      oddsNumerator T (physicalOddsWeight t) x y≤H t :=
    le_csSup ⟨1,fun n ⟨z,hz⟩ => hz ▸ (pair_odds_bounds T hC hmass _ z.1 z.2).2⟩
      (mem_range_self (x,y))
  have Hnonneg (t : ℝ) : 0≤H t := (pair_odds_bounds T hC hmass (physicalOddsWeight t)
    oddsZero oddsZero).1.trans (major t oddsZero oddsZero)
  have Hzero : H 0=0 := by
    have ht : physicalOddsWeight 0=1 := by apply Subtype.ext; exact Real.exp_zero
    unfold H
    rw [ht,maxOddsNumerator_at_one T hT]
  have Hm : Measurable H := by
    apply (measurable_maxOddsNumerator T hC hmass).comp
    exact (Real.continuous_exp.subtype_mk (fun t => Real.exp_nonneg t)).measurable
  have Hbd : (∫⁻ t,ENNReal.ofReal (H t) ∂σ)≤ENNReal.ofReal (D*ε) := by
    have hh : (∫⁻ t,ENNReal.ofReal (H t) ∂σ)≤
      ∫⁻ t, ENNReal.ofReal D * ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ := by
      apply lintegral_mono_ae
      have hc : ∀ᵐ t ∂σ,t∈Icc (0:ℝ) B := by rwa [ae_iff]
      filter_upwards [hc] with t ht
      have hval : H t=(1+Real.exp t)*binaryOddsWorstGain T t := by
        change H t=(1+Real.exp t)*(H t/(1+Real.exp t))
        rw [mul_div_cancel₀ _ (by positivity)]
      rw [hval,←ENNReal.ofReal_mul hD]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ?_)
      · exact add_le_add le_rfl (Real.exp_le_exp.2 ht.2)
      · exact div_nonneg (Hnonneg t) (by positivity)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
    exact (hh.trans (mul_le_mul_right htest _)).trans_eq (ENNReal.ofReal_mul hD).symm
  letI : IsProbabilityMeasure (binaryAffineEndpointMixture T v) :=
    binaryAffineEndpointMixture_probability T v
  apply probability_distance_from_real_events (T v) (binaryAffineEndpointMixture T v)
  intro A hA
  have hh := exact_transport_forces_aligned_binary_affinity σ hB hσ hM h T hT H
    (fun t _ => Hnonneg t) Hzero Hm (mul_nonneg hD hε) Hbd (fun t _ x y => major t x y) v A hA
  rw [binaryAffineEndpointMixture,measureReal_add_apply,finite_real_scalar,finite_real_scalar]
  change abs ((T v).real A-(v.val*(T oddsOne).real A+(1-v.val)*(T oddsZero).real A))≤K*ε
  convert hh using 1
  unfold K
  ring

#print axioms binaryOddsWorstGain_eq_sup_pairs
#print axioms ac_coupling_gives_actual_binary_linear_stability

section PhysicalAtoms
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

noncomputable def scalarAtomic (w : I→ℝ≥0∞) : Measure I :=
  ∑ i,w i • Measure.dirac i

theorem scalarAtomic_singleton (w : I→ℝ≥0∞) (i : I) : scalarAtomic w {i}=w i := by
  classical
  rw [scalarAtomic,Measure.finsetSum_apply,Finset.sum_eq_single i]
  · rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_singleton i),mul_one]
  · intro j _ hj
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [Set.indicator,hj]
  · exact fun h => False.elim (h (Finset.mem_univ _))

omit [MeasurableSingletonClass I] in
theorem scalarAtomic_univ (w : I→ℝ≥0∞) : scalarAtomic w univ=∑ i,w i := by
  simp only [scalarAtomic,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]

theorem scalarAtomic_reify (μ : Measure I) : scalarAtomic (fun i => μ {i})=μ := by
  rw [scalarAtomic,←Measure.sum_fintype,Measure.sum_smul_dirac]

omit [MeasurableSingletonClass I] in
theorem scalarAtomic_le_singletons {u v : I→ℝ≥0∞} (h : ∀ i,u i≤v i) :
    scalarAtomic u≤scalarAtomic v := by
  unfold scalarAtomic
  apply Finset.sum_le_sum
  intro i _
  apply Measure.le_iff.2
  intro A _
  rw [Measure.smul_apply,smul_eq_mul,Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_left (h i) _

theorem scalarAtomic_inf (u v : I→ℝ≥0∞) :
    (scalarAtomic u⊓scalarAtomic v)=scalarAtomic (fun i => min (u i) (v i)) := by
  apply le_antisymm
  · rw [←scalarAtomic_reify (scalarAtomic u⊓scalarAtomic v)]
    apply scalarAtomic_le_singletons
    intro i
    rw [←scalarAtomic_singleton u i,←scalarAtomic_singleton v i]
    exact le_min ((inf_le_left : scalarAtomic u⊓scalarAtomic v≤scalarAtomic u) {i})
      ((inf_le_right : scalarAtomic u⊓scalarAtomic v≤scalarAtomic v) {i})
  · exact le_inf (scalarAtomic_le_singletons (fun _ => min_le_left _ _))
      (scalarAtomic_le_singletons (fun _ => min_le_right _ _))

theorem scalarAtomic_weighted (w : I→ℝ≥0∞) (a : ℝ≥0) :
    a • scalarAtomic w=scalarAtomic (fun i => (a:ℝ≥0∞)*w i) := by
  rw [←scalarAtomic_reify (a • scalarAtomic w)]
  congr 1
  funext i
  rw [Measure.coe_nnreal_smul_apply,scalarAtomic_singleton]

theorem scalarAtomic_overlap_formula (u v : I→ℝ) (hu : ∀ i,0≤u i) (hv : ∀ i,0≤v i) :
    overlapDistance (scalarAtomic (fun i => ENNReal.ofReal (u i))) (scalarAtomic (fun i => ENNReal.ofReal (v i)))=
      (∑ i,u i)-∑ i,min (u i) (v i) := by
  rw [overlapDistance,scalarAtomic_inf,scalarAtomic_univ,scalarAtomic_univ,
    ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun i _ => lt_top_iff_ne_top.1 ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal,hu]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←ENNReal.ofReal_min,ENNReal.toReal_ofReal (le_min (hu i) (hv i))]

end PhysicalAtoms

noncomputable def oddsTagAmplitude (B : ℝ) : ℝ := 1/(4*(1+B))

noncomputable def oddsTagProfile (B : ℝ) (f : ℝ→ℝ) (j : Bool) (r : ℝ) : ℝ :=
  if j then 1/2+oddsTagAmplitude B*f (-r) else 1/2-oddsTagAmplitude B*f (-r)

noncomputable def oddsTagMass (B : ℝ) (f : ℝ→ℝ) (j : Bool) (v : ℝ) : ℝ :=
  if 0<v then v*oddsTagProfile B f j (Real.log v) else 0

theorem oddsTagAmplitude_pos {B : ℝ} (hB : 0≤B) : 0<oddsTagAmplitude B := by
  unfold oddsTagAmplitude
  positivity

theorem oddsTagProfile_floor {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ}
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (j : Bool) (r : ℝ) :
    oddsTagAmplitude B≤oddsTagProfile B f j r := by
  let c := oddsTagAmplitude B
  have hc : 0<c := oddsTagAmplitude_pos hB
  have hcp : c*(1+B)=1/4 := by
    dsimp [c,oddsTagAmplitude]
    field_simp [show (1+B)≠0 by positivity]
  have hg := hf (-r)
  cases j <;> simp only [oddsTagProfile,Bool.false_eq_true,ite_false,ite_true]
  · change c≤1/2-c*f (-r)
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hg.2)]
  · change c≤1/2+c*f (-r)
    nlinarith [mul_nonneg hc.le hg.1,mul_nonneg hc.le hB]

theorem oddsTagProfile_Lip {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ} (hf : LipschitzWith 1 f)
    (j : Bool) (x y : ℝ) :
    abs (oddsTagProfile B f j x-oddsTagProfile B f j y)≤oddsTagAmplitude B*abs (x-y) := by
  have H := hf.dist_le_mul (-x) (-y)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at H
  have hxy : abs (-x- -y)=abs (x-y) := by rw [show -x- -y=-(x-y) by ring,abs_neg]
  rw [hxy] at H
  let c := oddsTagAmplitude B
  have hc : 0≤c := (oddsTagAmplitude_pos hB).le
  cases h : j <;> simp only [oddsTagProfile,Bool.false_eq_true,ite_false,ite_true]
  · rw [show 1/2-c*f (-x)-(1/2-c*f (-y))=-(c*(f (-x)-f (-y))) by ring,
      abs_neg,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left H hc
  · rw [show 1/2+c*f (-x)-(1/2+c*f (-y))=c*(f (-x)-f (-y)) by ring,
      abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left H hc

theorem monotone_oddsTagMass {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ}
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f) (j : Bool) :
    Monotone (oddsTagMass B f j) := by
  let r := oddsTagProfile B f j
  let c := oddsTagAmplitude B
  have hc : 0≤c := (oddsTagAmplitude_pos hB).le
  intro u t hut
  by_cases hu : 0<u
  · have ht := hu.trans_le hut
    rw [oddsTagMass,ite_eq_left hu,oddsTagMass,ite_eq_left ht]
    have hLog : 0≤Real.log t-Real.log u := sub_nonneg.mpr (Real.log_le_log hu hut)
    have hDiff := oddsTagProfile_Lip hB hLip j (Real.log u) (Real.log t)
    have hDiff' : r (Real.log u)-r (Real.log t)≤c*(Real.log t-Real.log u) := by
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm (Real.log u) (Real.log t),abs_of_nonneg hLog] at hDiff
      exact hDiff
    have hBound : u*(Real.log t-Real.log u)≤t-u := by
      rw [←Real.log_div ht.ne' hu.ne']
      calc
        _ ≤ u*(t/u-1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hu)) hu.le
        _ = _ := by field_simp
    have he := mul_le_mul_of_nonneg_left hDiff' hu.le
    have hh := mul_le_mul_of_nonneg_left hBound hc
    have hM := mul_le_mul_of_nonneg_left (oddsTagProfile_floor hB hf j (Real.log t)) (sub_nonneg.mpr hut)
    change u*r (Real.log u)≤t*r (Real.log t)
    nlinarith
  · simp only [oddsTagMass,ite_eq_right hu]
    split_ifs with ht
    · exact mul_nonneg ht.le (hc.trans (oddsTagProfile_floor hB hf j _))
    · rfl

theorem oddsTagMass_sum (B : ℝ) (f : ℝ→ℝ) {v : ℝ} (hv : 0≤v) :
    (∑ j : Bool,oddsTagMass B f j v)=v := by
  rcases hv.eq_or_lt with h|h
  · simp [←h,oddsTagMass]
  · rw [Fintype.sum_bool]
    simp only [oddsTagMass,ite_eq_left h,oddsTagProfile,ite_true,Bool.false_eq_true,ite_false]
    ring

#print axioms scalarAtomic_overlap_formula
#print axioms monotone_oddsTagMass

abbrev BinaryTagSurface := Bool×Bool

noncomputable def binaryTagReal (B : ℝ) (f : ℝ→ℝ) (v : UnitOddsRow) (i : BinaryTagSurface) : ℝ :=
  oddsTagMass B f i.2 (if i.1 then v.val else 1-v.val)

noncomputable def binaryTagPhysical (B : ℝ) (f : ℝ→ℝ) (v : UnitOddsRow) : Measure BinaryTagSurface :=
  scalarAtomic (fun i => ENNReal.ofReal (binaryTagReal B f v i))

theorem oddsTagMass_nonneg {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ} (hf : ∀ x,f x∈Icc (0:ℝ) B)
    (j : Bool) (v : ℝ) : 0≤oddsTagMass B f j v := by
  unfold oddsTagMass
  split
  · rename_i H
    exact mul_nonneg H.le ((oddsTagAmplitude_pos hB).le.trans (oddsTagProfile_floor hB hf j _))
  · exact le_rfl

theorem binaryTagReal_sum (B : ℝ) (f : ℝ→ℝ) (v : UnitOddsRow) :
    (∑ i : BinaryTagSurface,binaryTagReal B f v i)=1 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [binaryTagReal,ite_true,Bool.false_eq_true,ite_false,
    oddsTagMass_sum B f v.property.1,oddsTagMass_sum B f (sub_nonneg.mpr v.property.2)]
  ring

theorem binaryTagPhysical_probability {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ} (hf : ∀ x,f x∈Icc (0:ℝ) B)
    (v : UnitOddsRow) : IsProbabilityMeasure (binaryTagPhysical B f v) := ⟨by
  rw [binaryTagPhysical,scalarAtomic_univ,←ENNReal.ofReal_sum_of_nonneg
    (fun j _ => oddsTagMass_nonneg hB hf j.2 _),binaryTagReal_sum,ENNReal.ofReal_one]⟩

theorem oddsTagMass_min_sum {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ}
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f)
    {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    (∑ j : Bool,min (oddsTagMass B f j u) (oddsTagMass B f j v))=min u v := by
  rcases le_total u v with h|h
  · simpa only [min_eq_left h,min_eq_left (monotone_oddsTagMass hB hf hLip _ h)] using oddsTagMass_sum B f hu
  · simpa only [min_eq_right h,min_eq_right (monotone_oddsTagMass hB hf hLip _ h)] using oddsTagMass_sum B f hv

theorem binaryTagPhysical_isometry {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ}
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f) (x y : UnitOddsRow) :
    overlapDistance (binaryTagPhysical B f x) (binaryTagPhysical B f y)=abs (x.val-y.val) := by
  rw [binaryTagPhysical,binaryTagPhysical,scalarAtomic_overlap_formula
    (u:=binaryTagReal B f x) (v:=binaryTagReal B f y)
    (fun i => oddsTagMass_nonneg hB hf i.2 _) (fun i => oddsTagMass_nonneg hB hf i.2 _),
    binaryTagReal_sum,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [binaryTagReal,ite_true,Bool.false_eq_true,ite_false,
    oddsTagMass_min_sum hB hf hLip x.property.1 y.property.1,
    oddsTagMass_min_sum hB hf hLip (sub_nonneg.mpr x.property.2) (sub_nonneg.mpr y.property.2)]
  rcases le_total x.val y.val with h|h
  · rw [min_eq_left h,min_eq_right (by linarith),abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,min_eq_left (by linarith),abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem oddsTagMass_exact_scale_change {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ}
    (k : ℝ→ℝ) (t : ℝ) (_hk : 0≤k t) (h : ∀ x,abs (f (x+t)-f x)≤k t)
    (j : Bool) {v : ℝ} (hv : 0≤v) :
    abs (Real.exp t*oddsTagMass B f j v-oddsTagMass B f j (Real.exp t*v))≤
      oddsTagAmplitude B*(Real.exp t*v)*k t := by
  rcases hv.eq_or_lt with he|hvp
  · rw [←he,mul_zero]
    simp [oddsTagMass]
  · have ht := Real.exp_pos t
    have htp := mul_pos ht hvp
    rw [oddsTagMass,ite_eq_left hvp,oddsTagMass,ite_eq_left htp,
      Real.log_mul ht.ne' hvp.ne',Real.log_exp]
    have H := h (-(t+Real.log v))
    rw [show -(t+Real.log v)+t= -Real.log v by ring] at H
    let c := oddsTagAmplitude B
    let m := Real.exp t*v
    have hm : 0≤c*m := mul_nonneg (oddsTagAmplitude_pos hB).le htp.le
    rw [←mul_assoc]
    change abs (m*oddsTagProfile B f j (Real.log v)-m*oddsTagProfile B f j (t+Real.log v))≤c*m*k t
    cases h : j
    · simp only [oddsTagProfile,Bool.false_eq_true,ite_false]
      change abs (m*(1/2-c*f (-Real.log v))-m*(1/2-c*f (-(t+Real.log v))))≤_
      rw [show m*(1/2-c*f (-Real.log v))-m*(1/2-c*f (-(t+Real.log v)))=
        -(c*m*(f (-Real.log v)-f (-(t+Real.log v)))) by ring,abs_neg,abs_mul,abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left H hm
    · simp only [oddsTagProfile,ite_true]
      change abs (m*(1/2+c*f (-Real.log v))-m*(1/2+c*f (-(t+Real.log v))))≤_
      rw [show m*(1/2+c*f (-Real.log v))-m*(1/2+c*f (-(t+Real.log v)))=
        c*m*(f (-Real.log v)-f (-(t+Real.log v))) by ring,abs_mul,abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left H hm

theorem oddsTag_scaled_min_lower {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ}
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f)
    (k : ℝ→ℝ) (t : ℝ) (hk : 0≤k t) (h : ∀ x,abs (f (x+t)-f x)≤k t)
    {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    (∑ j : Bool,min (Real.exp t*oddsTagMass B f j x) (oddsTagMass B f j y))≥
      min (Real.exp t*x) y-2*oddsTagAmplitude B*(Real.exp t*x)*k t := by
  let E := oddsTagAmplitude B*(Real.exp t*x)*k t
  have hE : 0≤E := by
    dsimp [E]
    exact mul_nonneg (mul_nonneg (oddsTagAmplitude_pos hB).le (mul_nonneg (Real.exp_nonneg _) hx)) hk
  have H (j : Bool) :
      min (oddsTagMass B f j (Real.exp t*x)) (oddsTagMass B f j y)-E≤
      min (Real.exp t*oddsTagMass B f j x) (oddsTagMass B f j y) := by
    have h := (abs_le.mp (oddsTagMass_exact_scale_change hB k t hk h j hx)).1
    exact le_min (by linarith [min_le_left (oddsTagMass B f j (Real.exp t*x)) (oddsTagMass B f j y)])
      (by linarith [min_le_right (oddsTagMass B f j (Real.exp t*x)) (oddsTagMass B f j y)])
  have HH := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ:Finset Bool)) => H i)
  rw [Finset.sum_sub_distrib,oddsTagMass_min_sum hB hf hLip (mul_nonneg (Real.exp_nonneg _) hx) hy] at HH
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at HH
  have hE' : 2*E=2*oddsTagAmplitude B*(Real.exp t*x)*k t := by dsimp [E]; ring
  simpa only [hE'] using HH

#print axioms binaryTagPhysical_isometry
#print axioms oddsTag_scaled_min_lower

theorem binaryTag_numerator_bound {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ}
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f)
    (k : ℝ→ℝ) (t : ℝ) (hk : 0≤k t) (h : ∀ x,abs (f (x+t)-f x)≤k t)
    (x y : UnitOddsRow) :
    oddsNumerator (binaryTagPhysical B f) (physicalOddsWeight t) x y≤
      2*oddsTagAmplitude B*Real.exp t*k t := by
  let a := physicalOddsWeight t
  have hW (j : BinaryTagSurface) : 0≤binaryTagReal B f x j := oddsTagMass_nonneg hB hf j.2 _
  have hY (j : BinaryTagSurface) : 0≤binaryTagReal B f y j := oddsTagMass_nonneg hB hf j.2 _
  have he : ((a • binaryTagPhysical B f x)⊓binaryTagPhysical B f y).real univ =
      ∑ i : BinaryTagSurface,min ((a:ℝ)*binaryTagReal B f x i) (binaryTagReal B f y i) := by
    rw [binaryTagPhysical,binaryTagPhysical,scalarAtomic_weighted,scalarAtomic_inf,
      measureReal_def,scalarAtomic_univ]
    have hfin (j : BinaryTagSurface) :
        min ((a:ℝ≥0∞)*ENNReal.ofReal (binaryTagReal B f x j))
           (ENNReal.ofReal (binaryTagReal B f y j))≠∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    rw [ENNReal.toReal_sum (fun j _ => hfin j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.toReal_min (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (hW _),
      ENNReal.toReal_ofReal (hY _)]
  have h1 := oddsTag_scaled_min_lower hB hf hLip k t hk h x.property.1 y.property.1
  have h2 := oddsTag_scaled_min_lower hB hf hLip k t hk h (sub_nonneg.mpr x.property.2) (sub_nonneg.mpr y.property.2)
  change min ((a:ℝ)*x.val) y.val+min ((a:ℝ)*(1-x.val)) (1-y.val)-
    ((a • binaryTagPhysical B f x)⊓binaryTagPhysical B f y).real univ≤_
  rw [he,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [binaryTagReal,ite_true,Bool.false_eq_true,ite_false]
  have hA : (a:ℝ)=Real.exp t := rfl
  rw [hA]
  nlinarith

theorem binaryTag_worst_odds_gain_bound {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ}
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f)
    (k : ℝ→ℝ) (t : ℝ) (hk : 0≤k t) (h : ∀ x,abs (f (x+t)-f x)≤k t) :
    binaryOddsWorstGain (binaryTagPhysical B f) t≤2*oddsTagAmplitude B*k t := by
  letI (v : UnitOddsRow) := binaryTagPhysical_probability hB hf v
  unfold binaryOddsWorstGain
  apply (div_le_iff₀ (by positivity : 0<1+Real.exp t)).2
  apply csSup_le (range_nonempty _)
  rintro g ⟨z,rfl⟩
  have hh := binaryTag_numerator_bound hB hf hLip k t hk h z.1 z.2
  have h' : 0 ≤ 2*oddsTagAmplitude B*k t := by positivity [(oddsTagAmplitude_pos hB).le]
  nlinarith

theorem overlapDistance_abs_real_event {Ω : Type*} [MeasurableSpace Ω]
    (p q : Measure Ω) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {A : Set Ω}
    (hA : MeasurableSet A) : abs (p.real A-q.real A)≤overlapDistance p q := by
  have hh := (finite_meet_is_exact_cut p q).1 A hA
  have hz := (finite_meet_is_exact_cut p q).1 Aᶜ hA.compl
  rw [compl_compl] at hz
  have measureCut (u : Measure Ω) [IsProbabilityMeasure u] : u.real A+u.real Aᶜ=1 := by
    rw [measureReal_def,measureReal_def,←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hA,measure_univ,ENNReal.toReal_one]
  unfold overlapDistance
  rw [measure_univ,ENNReal.toReal_one,←measureReal_def]
  exact abs_le.mpr ⟨by linarith [measureCut q],by linarith [measureCut p]⟩

theorem binaryTagPhysical_affine_lower {B w : ℝ} (hw : w∈Icc (0:ℝ) B) {f : ℝ→ℝ}
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hf0 : f 0=0)
    (J : UnitOddsRow→Measure BinaryTagSurface) [∀ x,IsProbabilityMeasure (J x)]
    (hJ : ∀ x,J x=binaryAffineEndpointMixture J x)
    (D : ℝ) (hD : ∀ x,overlapDistance (binaryTagPhysical B f x) (J x)≤D) :
    oddsTagAmplitude B*Real.exp (-B)*f w≤2*D := by
  have hB := hw.1.trans hw.2
  let T := binaryTagPhysical B f
  letI (v : UnitOddsRow) := binaryTagPhysical_probability hB hf v
  let A : Set BinaryTagSurface := {(true,true)}
  have hA : MeasurableSet A := measurableSet_singleton _
  let z : UnitOddsRow := ⟨Real.exp (-w),Real.exp_nonneg _,Real.exp_le_one_iff.2 (neg_nonpos.mpr hw.1)⟩
  let v := z.val
  have hv : 0<v := Real.exp_pos _
  have hval (x : UnitOddsRow) : (T x).real A=oddsTagMass B f true x.val := by
    change (scalarAtomic (fun i => ENNReal.ofReal (binaryTagReal B f x i))).real {(true,true)}=_
    rw [measureReal_def,scalarAtomic_singleton]
    change (ENNReal.ofReal (oddsTagMass B f true x.val)).toReal=_
    exact ENNReal.toReal_ofReal (oddsTagMass_nonneg hB hf true _)
  have h0 : (T oddsZero).real A=0 := by rw [hval]; simp [oddsTagMass,oddsZero]
  have h1 : (T oddsOne).real A=1/2 := by
    rw [hval]
    simp [oddsTagMass,oddsTagProfile,oddsOne,hf0]
  have hz : (T z).real A=v/2+oddsTagAmplitude B*v*f w := by
    rw [hval,oddsTagMass,ite_eq_left hv,oddsTagProfile]
    simp only [ite_true]
    change v*(1/2+oddsTagAmplitude B*f (-Real.log v))=_
    rw [show Real.log v= -w from Real.log_exp _,neg_neg]
    ring
  have hJz : (J z).real A=v*(J oddsOne).real A+(1-v)*(J oddsZero).real A := by
    calc
      _ = (binaryAffineEndpointMixture J z).real A := congrArg (fun μ : Measure BinaryTagSurface => μ.real A) (hJ z)
      _ = _ := by
        rw [binaryAffineEndpointMixture,measureReal_add_apply,finite_real_scalar,finite_real_scalar]
        rfl
  have E (x : UnitOddsRow) : abs ((T x).real A-(J x).real A)≤D :=
    (overlapDistance_abs_real_event (T x) (J x) hA).trans (hD x)
  have hE0 := (abs_le.mp (E oddsZero)).1
  have hE1 := (abs_le.mp (E oddsOne)).1
  have hEz := (abs_le.mp (E z)).2
  rw [h0] at hE0
  rw [h1] at hE1
  rw [hz,hJz] at hEz
  have hl : oddsTagAmplitude B*v*f w≤2*D := by
    nlinarith [mul_le_mul_of_nonneg_left hE0 (sub_nonneg.mpr z.property.2),
      mul_le_mul_of_nonneg_left hE1 z.property.1]
  have hvB : Real.exp (-B)≤v := Real.exp_le_exp.mpr (by linarith [hw.2])
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvB (oddsTagAmplitude_pos hB).le) (hf w).1).trans hl

#print axioms binaryTag_worst_odds_gain_bound
#print axioms binaryTagPhysical_affine_lower

theorem tagged_lipschitz_forces_large_actual_binary_ratio
    (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B w : ℝ} (hw : w∈Icc (0:ℝ) B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0)
    {K δ : ℝ} (hK : 0≤K) (hδ : 0<δ) {c f : ℝ→ℝ}
    (hci : Integrable c σ) (hc : ∀ t,0≤c t) (hLip : LipschitzWith 1 f)
    (hf0 : f 0=0) (hf : ∀ t,f t∈Icc (0:ℝ) B)
    (hmove : ∀ t∈Icc (0:ℝ) B,∀ x,abs (f (x+t)-f x)≤c t)
    (hsep : (4*K*Real.exp B)*(∫ t,c t ∂σ)<f w) :
    ∃ (T : UnitOddsRow→Measure BinaryTagSurface),
      (∀ x,IsProbabilityMeasure (T x)) ∧
      (∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val)) ∧
      ∃ ε : ℝ, 0<ε ∧ ε<δ ∧
        (∫⁻ t,ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ)≤ENNReal.ofReal ε ∧
        ∀ (J : UnitOddsRow→Measure BinaryTagSurface) [∀ x,IsProbabilityMeasure (J x)],
          (∀ x,J x=binaryAffineEndpointMixture J x) →
          ∃ x : UnitOddsRow, K*ε<overlapDistance (T x) (J x) := by
  have hB : 0≤B := hw.1.trans hw.2
  let a := oddsTagAmplitude B
  have ha : 0<a := oddsTagAmplitude_pos hB
  let I := ∫ t,c t ∂σ
  have hI : 0≤I := integral_nonneg hc
  let C := 4*K*Real.exp B
  have hC : 0≤C := by positivity
  have hgap : 0<f w-C*I := sub_pos.2 hsep
  let η := (f w-C*I)/(2*(C+1))
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : C*(I+η)<f w := by
    have h0 : C*η≤(f w-C*I)/2 := by
      dsimp [η]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    linarith
  let d := 2*a*(I+η)
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨l,hl,hllt⟩ := exists_between (lt_min (zero_lt_one : (0:ℝ)<1) (div_pos hδ hd))
  have hl1 : l≤1 := (hllt.trans_le (min_le_left _ _)).le
  have hlδ : l*d<δ := (lt_div_iff₀ hd).1 (hllt.trans_le (min_le_right _ _))
  let ε := l*d
  have hε : 0<ε := mul_pos hl hd
  let F (x : ℝ) := l*f x
  have hF (x : ℝ) : F x∈Icc (0:ℝ) B :=
    ⟨mul_nonneg hl.le (hf x).1,(mul_le_mul_of_nonneg_right hl1 (hf x).1).trans
      (by simpa only [one_mul] using (hf x).2)⟩
  have hFL : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := hLip.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hh ⊢
    rw [show F x-F y=l*(f x-f y) by dsimp [F]; ring,abs_mul,abs_of_nonneg hl.le]
    exact (mul_le_mul_of_nonneg_right hl1 (abs_nonneg _)).trans (by simpa only [one_mul] using hh)
  have hF0 : F 0=0 := by simp [F,hf0]
  let T := binaryTagPhysical B F
  haveI (x : UnitOddsRow) : IsProbabilityMeasure (T x) := binaryTagPhysical_probability hB hF x
  have hT := binaryTagPhysical_isometry hB hF hFL
  refine ⟨T,inferInstance,hT,ε,hε,hlδ,?_,?_⟩
  · let k (x : ℝ) := l*c x
    have htest : (∫⁻ t,ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ) ≤
        ∫⁻ t,ENNReal.ofReal (2*a*l)*ENNReal.ofReal (c t) ∂σ := by
      apply lintegral_mono_ae
      have hσ' : ∀ᵐ t ∂σ,t∈Icc (0:ℝ) B := by rwa [ae_iff]
      filter_upwards [hσ'] with t ht
      have hm (x : ℝ) : abs (F (x+t)-F x)≤k t := by
        rw [show F (x+t)-F x=l*(f (x+t)-f x) by dsimp [F]; ring,abs_mul,
          abs_of_nonneg hl.le]
        exact mul_le_mul_of_nonneg_left (hmove t ht x) hl.le
      have hh := binaryTag_worst_odds_gain_bound hB hF hFL k t (mul_nonneg hl.le (hc t)) hm
      rw [←ENNReal.ofReal_mul (by positivity : 0≤2*a*l)]
      exact ENNReal.ofReal_le_ofReal (hh.trans_eq (by dsimp [k,a]; ring))
    apply htest.trans
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ←ofReal_integral_eq_lintegral_ofReal hci (Filter.Eventually.of_forall hc),
      ←ENNReal.ofReal_mul (by positivity : 0≤2*a*l)]
    apply ENNReal.ofReal_le_ofReal
    change 2*a*l*I≤l*(2*a*(I+η))
    nlinarith [mul_nonneg (mul_nonneg ha.le hl.le) hη.le]
  · intro J _ hJ
    by_contra! H
    have hL := binaryTagPhysical_affine_lower hw hF hF0 J hJ (K*ε) H
    have hinv : Real.exp (-B)*Real.exp B=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    have hZ := mul_le_mul_of_nonneg_right hL (Real.exp_nonneg B)
    change a*Real.exp (-B)*(l*f w)*Real.exp B≤2*(K*(l*d))*Real.exp B at hZ
    have h1 : a*Real.exp (-B)*(l*f w)*Real.exp B=a*l*f w := by
      calc
        _ = a*l*f w*(Real.exp (-B)*Real.exp B) := by ring
        _ = _ := by rw [hinv,mul_one]
    have h2 : 2*(K*(l*d))*Real.exp B=a*l*(C*(I+η)) := by
      dsimp [d,C]
      ring
    rw [h1,h2] at hZ
    exact ((mul_lt_mul_of_pos_left hη' (mul_pos ha hl)).not_ge hZ)

#print axioms tagged_lipschitz_forces_large_actual_binary_ratio

open InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem not_ac_implies_unbounded_binary_stability_ratio
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B : ℝ} (hB : 0<B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hn : ¬HasNonzeroACSignedCoupling σ)
    {K δ : ℝ} (hK : 0≤K) (hδ : 0<δ) :
    ∃ (T : UnitOddsRow→Measure BinaryTagSurface),
      (∀ x,IsProbabilityMeasure (T x)) ∧
      (∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val)) ∧
      ∃ ε : ℝ, 0<ε ∧ ε<δ ∧
        (∫⁻ t,ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ)≤ENNReal.ofReal ε ∧
        ∀ (J : UnitOddsRow→Measure BinaryTagSurface) [∀ x,IsProbabilityMeasure (J x)],
          (∀ x,J x=binaryAffineEndpointMixture J x) →
          ∃ x : UnitOddsRow, K*ε<overlapDistance (T x) (J x) := by
  obtain ⟨E,hE,hEfull,hEn⟩ : ∃ E : Set ℝ,MeasurableSet E ∧ σ Eᶜ=0 ∧ AddSubgroup.closure E≠⊤ := by
    by_contra! H
    exact hn (full_measure_groups_give_ac_signed_coupling σ B hB.le hσ H)
  obtain ⟨w,hw,hwn⟩ : ∃ w : ℝ,w∈Icc (0:ℝ) B ∧ w∉AddSubgroup.closure E := by
    by_contra! H
    exact hEn (subgroup_eq_top_of_contains_interval hB H)
  let M : ℝ≥0 := ⟨4*K*Real.exp B,by positivity⟩
  have hno : ¬∃ p : ProbabilityMeasure (OddsTape B),
      tapeCounts (p:Measure (OddsTape B))≤M • σ ∧
        ∀ n,(p:Measure (OddsTape B)) (odStop n ∩ {x | odValue n x≠w})=0 := by
    rintro ⟨p,hc,he⟩
    exact hwn (exact_tape_hit_all_full_sets σ (show (M:ℝ≥0∞)≠∞ from ENNReal.coe_ne_top) E hE hEfull p hc he)
  obtain ⟨c,f,_,hci,hc,hLip,h0,hf,hmove,hsep⟩ := finite_price_gives_lipschitz_odds_separator σ M hw hno
  exact tagged_lipschitz_forces_large_actual_binary_ratio σ hw hσ hK hδ hci hc hLip h0 hf hmove hsep

def HasActualUniformBinaryLinearRate (σ : Measure ℝ) : Prop :=
  ∃ K : ℝ, 0≤K ∧ ∃ δ : ℝ, 0<δ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (T : UnitOddsRow→Measure Ω)
      [∀ x,IsProbabilityMeasure (T x)],
      (∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val)) →
      ∀ ε : ℝ, 0<ε → ε<δ →
        (∫⁻ t,ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ)≤ENNReal.ofReal ε →
        ∃ (J : UnitOddsRow→Measure Ω), (∀ x,IsProbabilityMeasure (J x)) ∧
          (∀ x,J x=binaryAffineEndpointMixture J x) ∧
          ∀ x,overlapDistance (T x) (J x)≤K*ε

theorem binaryAffineEndpointMixture_endpoints {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) :
    binaryAffineEndpointMixture T oddsZero=T oddsZero ∧
      binaryAffineEndpointMixture T oddsOne=T oddsOne := by
  constructor
  · rw [binaryAffineEndpointMixture,
      show oddsAffinePlusWeight oddsZero=0 by rfl,
      show oddsAffineMinusWeight oddsZero=1 by apply Subtype.ext; simp [oddsAffineMinusWeight,oddsZero],
      zero_smul,one_smul,zero_add]
  · rw [binaryAffineEndpointMixture,
      show oddsAffinePlusWeight oddsOne=1 by rfl,
      show oddsAffineMinusWeight oddsOne=0 by apply Subtype.ext; simp [oddsAffineMinusWeight,oddsOne],
      one_smul,zero_smul,add_zero]

theorem binary_actual_linear_rate_iff_ac_coupling (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B : ℝ} (hB : 0<B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) :
    HasActualUniformBinaryLinearRate σ ↔ HasNonzeroACSignedCoupling σ := by
  constructor
  · intro stable
    by_contra hn
    obtain ⟨K,hK,δ,hδ,H⟩ := stable
    obtain ⟨T,hP,hT,ε,hε,hδε,hbudget,hbad⟩ :=
      not_ac_implies_unbounded_binary_stability_ratio σ hB hσ hn hK hδ
    letI (x : UnitOddsRow) := hP x
    obtain ⟨J,hJP,hJa,hD⟩ := H BinaryTagSurface T hT ε hε hδε hbudget
    letI (x : UnitOddsRow) := hJP x
    obtain ⟨z,hz⟩ := hbad J hJa
    exact hz.not_ge (hD z)
  · intro hac
    obtain ⟨K,hK,H⟩ := ac_coupling_gives_actual_binary_linear_stability σ hB hσ hac
    refine ⟨K,hK,1,zero_lt_one,?_⟩
    intro Ω _ T _ hT ε hε _ htest
    refine ⟨binaryAffineEndpointMixture T,binaryAffineEndpointMixture_probability T,?_,?_⟩
    · intro x
      change binaryAffineEndpointMixture T x =
        oddsAffinePlusWeight x • binaryAffineEndpointMixture T oddsOne +
          oddsAffineMinusWeight x • binaryAffineEndpointMixture T oddsZero
      rw [(binaryAffineEndpointMixture_endpoints T).1,(binaryAffineEndpointMixture_endpoints T).2]
      rfl
    · exact H Ω T hT ε hε.le htest

#print axioms not_ac_implies_unbounded_binary_stability_ratio
#print axioms binary_actual_linear_rate_iff_ac_coupling

def HasActualUniformBinaryConvergence (σ : Measure ℝ) : Prop :=
  ∀ η : ℝ, 0<η → ∃ ε : ℝ, 0<ε ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (T : UnitOddsRow→Measure Ω)
      [∀ x,IsProbabilityMeasure (T x)],
      (∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val)) →
      (∫⁻ t,ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ)≤ENNReal.ofReal ε →
      ∃ (J : UnitOddsRow→Measure Ω), (∀ x,IsProbabilityMeasure (J x)) ∧
        (∀ x,J x=binaryAffineEndpointMixture J x) ∧
        ∀ x,overlapDistance (T x) (J x)≤η

theorem binary_convergence_requires_dense_support (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B : ℝ} (hB : 0<B) (hconv : HasActualUniformBinaryConvergence σ) :
    Dense ((AddSubgroup.closure (oddsLawSupport σ) : AddSubgroup ℝ) : Set ℝ) := by
  let F := AddSubgroup.closure (oddsLawSupport σ)
  let G := F.topologicalClosure
  have hG0 : (0:ℝ) ∈ G := G.zero_mem
  have hclosed : IsClosed (G : Set ℝ) := F.isClosed_topologicalClosure
  by_contra hn
  obtain ⟨w,hw,hwn⟩ : ∃ w : ℝ,w∈Icc (0:ℝ) B ∧ w∉G := by
    by_contra! H
    have h := subgroup_eq_top_of_contains_interval hB H
    exact hn (dense_iff_closure_eq.2 (by change (G:Set ℝ)=univ; rw [h]; rfl))
  let f (r : ℝ) := min B (Metric.infDist r (G : Set ℝ))
  have h0 : f 0=0 := by simp [f,Metric.infDist_zero_of_mem hG0,min_eq_right hB.le]
  have hf (r : ℝ) : f r∈Icc (0:ℝ) B :=
    ⟨le_min hB.le Metric.infDist_nonneg,min_le_left _ _⟩
  have h1 : 0<f w := by
    apply lt_min hB
    apply (Metric.infDist_pos_iff_notMem_closure ⟨0,hG0⟩).1
    rw [hclosed.closure_eq]
    exact hwn
  have hLip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    have hd := (Metric.lipschitz_infDist_pt (G:Set ℝ)).dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hd
    have hm := abs_le.mp hd
    have hmin (a b d : ℝ) (hd0 : 0≤d) (hab : a≤b+d) :
        min B a≤min B b+d := by
      rw [←min_add_add_right]
      exact min_le_min (by linarith) hab
    change abs (min B (Metric.infDist x ↑G)-min B (Metric.infDist y ↑G))≤_
    have hleft := hmin (Metric.infDist y ↑G) (Metric.infDist x ↑G) (abs (x-y))
      (abs_nonneg _) (by linarith [hm.1])
    have hright := hmin (Metric.infDist x ↑G) (Metric.infDist y ↑G) (abs (x-y))
      (abs_nonneg _) (by linarith [hm.2])
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hperiod (t : ℝ) (ht : t∈oddsLawSupport σ) (r : ℝ) : f (r+t)=f r := by
    have ht' : t∈G := F.le_topologicalClosure (AddSubgroup.subset_closure ht)
    have hIso : Isometry (fun x : ℝ => x+t) := isometry_add_right t
    have hIm : (fun x : ℝ => x+t) '' (G:Set ℝ)=(G:Set ℝ) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact G.add_mem hy ht'
      · intro hx
        exact ⟨x-t,G.sub_mem hx ht',sub_add_cancel _ _⟩
    have hr := Metric.infDist_image (x:=r) (t:=(G:Set ℝ)) hIso
    rw [hIm] at hr
    exact congrArg (min B) hr
  let T := binaryTagPhysical B f
  letI (x : UnitOddsRow) : IsProbabilityMeasure (T x) := binaryTagPhysical_probability hB.le hf x
  have hT : ∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val) :=
    binaryTagPhysical_isometry hB.le hf hLip
  have hbudget : (∫⁻ t, ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ)=0 := by
    have he : ∀ᵐ t ∂σ, t∈oddsLawSupport σ := by
      rw [ae_iff]
      exact (oddsLawSupport_borel_conull σ).2
    have e : (fun t => ENNReal.ofReal (binaryOddsWorstGain T t))=ᵐ[σ] fun _=>0 := by
      filter_upwards [he] with t ht
      have hh := binaryTag_worst_odds_gain_bound hB.le hf hLip (fun _ : ℝ=>0)
        t le_rfl (fun r => by rw [hperiod t ht r]; simp)
      exact ENNReal.ofReal_eq_zero.mpr (by simpa [T] using hh)
    rw [lintegral_congr_ae e,lintegral_zero]
  let a := oddsTagAmplitude B
  have ha : 0<a := oddsTagAmplitude_pos hB.le
  let η := a*Real.exp (-B)*f w/4
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨ε,_,H⟩ := hconv η hη
  obtain ⟨J,hJP,hJ,hD⟩ := H BinaryTagSurface T hT (hbudget.trans_le zero_le)
  letI (x : UnitOddsRow) : IsProbabilityMeasure (J x) := hJP x
  have hb := binaryTagPhysical_affine_lower hw hf h0 J hJ η hD
  change a*Real.exp (-B)*f w≤2*(a*Real.exp (-B)*f w/4) at hb
  have hp := mul_pos (mul_pos ha (Real.exp_pos (-B))) h1
  linarith

#print axioms binary_convergence_requires_dense_support

theorem physical_signed_word_approximation (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B x d : ℝ} (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hd : 0<d)
    (h : HasSignedWord (oddsLawSupport σ) x) :
    ∃ (n : ℕ) (p : Measure (PhysicalSignedPath n)) (M : ℝ≥0∞),
      IsProbabilityMeasure p ∧ M≠∞ ∧ signedPathCounts p≤M • σ ∧
        ∀ᵐ w ∂p, (∀ j,(w j).2∈Icc (0:ℝ) B) ∧ abs (x-signedPathValue w)≤d := by
  classical
  obtain ⟨n,s,v,hv,hx⟩ := h
  let b := d/((n:ℝ)+1)
  have hb : 0<b := by positivity
  let V (i : Fin n) := Metric.ball (v i) b
  let c (i : Fin n) := (σ (V i))⁻¹
  have hVp (i : Fin n) : 0<σ (V i) := hv i b hb
  have hVme (i : Fin n) : MeasurableSet (V i) := Metric.isOpen_ball.measurableSet
  let α (i : Fin n) := c i • σ.restrict (V i)
  have hprob (i : Fin n) : IsProbabilityMeasure (α i) := ⟨by
    simp only [α,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (hVp i).ne' (measure_ne_top _ _)⟩
  obtain ⟨q,hq,hqα⟩ := finite_product_probability n α hprob
  letI : IsProbabilityMeasure q := hq
  let tag (a : Fin n→ℝ) : PhysicalSignedPath n := fun i => (s i,a i)
  have ht : Measurable tag :=
    measurable_pi_iff.mpr fun i => measurable_const.prodMk (measurable_pi_apply i)
  let p := q.map tag
  have hp : IsProbabilityMeasure p := ⟨by
    rw [Measure.map_apply ht MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let M : ℝ≥0∞ := ∑ i,c i
  have hM : M≠∞ := ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.inv_ne_top.2 (hVp i).ne'
  refine ⟨n,p,M,hp,hM,?_,?_⟩
  · apply Measure.le_iff.2
    intro A hA
    rw [signedPathCounts,Measure.finsetSum_apply]
    calc
      _ = ∑ i, α i A := by
        apply Finset.sum_congr rfl
        intro i _
        have hstep : Measurable (fun x : PhysicalSignedPath n => (x i).2) :=
          measurable_snd.comp (measurable_pi_apply i)
        rw [show p=q.map tag from rfl,Measure.map_map hstep ht]
        exact congrArg (fun μ : Measure ℝ => μ A) (hqα i)
      _ ≤ ∑ i,c i*σ A := Finset.sum_le_sum fun i _ => by
        rw [show α i=c i • σ.restrict (V i) from rfl,Measure.smul_apply,smul_eq_mul]
        exact mul_le_mul_right (Measure.restrict_le_self A) _
      _ = (M • σ) A := by rw [Measure.smul_apply,smul_eq_mul,Finset.sum_mul]
  · have hread (i : Fin n) :
        ∀ᵐ y ∂α i, y∈Icc (0:ℝ) B ∧ y∈V i := by
      rw [ae_iff]
      change α i (Icc (0:ℝ) B ∩ V i)ᶜ=0
      rw [show α i=c i • σ.restrict (V i) from rfl,
        Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_Icc.inter (hVme i)).compl]
      have hh : (Icc (0:ℝ) B ∩ V i)ᶜ∩V i⊆(Icc (0:ℝ) B)ᶜ := by
        intro y hy hy'
        exact hy.1 ⟨hy',hy.2⟩
      rw [measure_mono_null hh hσ,mul_zero]
    have hnear : ∀ᵐ y ∂q,∀ i,y i∈Icc (0:ℝ) B ∧ y i∈V i := by
      apply ae_all_iff.2
      intro i
      apply (ae_map_iff (measurable_pi_apply i).aemeasurable
        (measurableSet_Icc.inter (hVme i))).1
      rw [hqα]
      exact hread i
    have hval : Measurable (signedPathValue (n:=n)) := by
      unfold signedPathValue
      apply Finset.measurable_sum
      intro i _
      have hstep : Measurable (fun y : PhysicalSignedPath n => (y i).2) :=
        measurable_snd.comp (measurable_pi_apply i)
      have hs : Measurable (fun y : PhysicalSignedPath n => (y i).1) :=
        measurable_fst.comp (measurable_pi_apply i)
      exact hstep.ite (hs (measurableSet_singleton true)) hstep.neg
    have hM' : MeasurableSet {y : PhysicalSignedPath n |
        (∀ j,(y j).2∈Icc (0:ℝ) B) ∧ abs (x-signedPathValue y)≤d} := by
      have hh (j : Fin n) : Measurable (fun y : PhysicalSignedPath n => (y j).2) :=
        measurable_snd.comp (measurable_pi_apply j)
      have he : {y : PhysicalSignedPath n |
          (∀ j,(y j).2∈Icc (0:ℝ) B) ∧ abs (x-signedPathValue y)≤d} =
          (⋂ j : Fin n, {y | (y j).2∈Icc (0:ℝ) B}) ∩ {y | abs (x-signedPathValue y)≤d} := by
        ext y
        simp
      rw [he]
      exact (MeasurableSet.iInter fun j => hh j measurableSet_Icc).inter
        (measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub hval)) measurable_const)
    change ∀ᵐ y ∂(q.map tag),y ∈ {y : PhysicalSignedPath n |
      (∀ j,(y j).2∈Icc (0:ℝ) B) ∧ abs (x-signedPathValue y)≤d}
    apply (ae_map_iff ht.aemeasurable hM').2
    filter_upwards [hnear] with y hy
    refine ⟨fun i => (hy i).1,?_⟩
    change abs (x-(∑ i,if s i then y i else -(y i)))≤d
    rw [←hx,signedSum,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ = ∑ i : Fin n, abs (v i-y i) := by
        apply Finset.sum_congr rfl
        intro i _
        cases hs : s i
        · simp only [Bool.false_eq_true,ite_false]
          rw [show -v i- -(y i)=-(v i-y i) by ring,abs_neg]
        · simp
      _ ≤ ∑ _ : Fin n,b := Finset.sum_le_sum fun i _ => by
        have hni := Metric.mem_ball.1 (hy i).2
        rw [dist_comm,Real.dist_eq] at hni
        exact hni.le
      _ ≤ d := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        dsimp [b]
        rw [←mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).2
        linarith

theorem scalar_dilation_uniform_in_exponent (F : ℝ→ℝ)
    (hF : ∀ z∈Icc (0:ℝ) 1,F z∈Icc (0:ℝ) z)
    (hLip : ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,abs (F x-F y)≤abs (x-y))
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) {v w : ℝ} (hv : 0≤v) (hw : 0≤w) :
    abs (Real.exp v*F (u*Real.exp (-v)) - Real.exp w*F (u*Real.exp (-w))) ≤ 2*abs (v-w) := by
  suffices H : ∀ (a b : ℝ),0≤a → a≤b →
      abs (Real.exp a*F (u*Real.exp (-a)) - Real.exp b*F (u*Real.exp (-b))) ≤ 2*(b-a) by
    rcases le_total v w with he|he
    · rw [abs_of_nonpos (sub_nonpos.2 he),neg_sub]
      exact H v w hv he
    · rw [abs_sub_comm (Real.exp v*F _),abs_of_nonneg (sub_nonneg.2 he)]
      exact H w v hw he
  intro a b ha hab
  have hb : 0≤b := ha.trans hab
  let x := u*Real.exp (-a)
  let y := u*Real.exp (-b)
  have hm (t : ℝ) (ht : 0≤t) : u*Real.exp (-t)∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hu.1 (Real.exp_nonneg _), by
      exact (mul_le_mul_of_nonneg_right hu.2 (Real.exp_nonneg _)).trans
        (by rw [one_mul]; exact Real.exp_le_one_iff.2 (neg_nonpos.mpr ht))⟩
  have hx := hm a ha
  have hy := hm b hb
  have hyx : y≤x := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hu.1
  have hE : Real.exp (-b)≤Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have hE' : Real.exp a≤Real.exp b := Real.exp_le_exp.mpr hab
  have hcalc : Real.exp a*(x-y)=u*(1-Real.exp (a-b)) := by
    dsimp [x,y]; rw [mul_sub,mul_left_comm (Real.exp a),mul_left_comm (Real.exp a),
     ←Real.exp_add,←Real.exp_add,add_neg_cancel,Real.exp_zero,sub_eq_add_neg]; ring
  have hcalc' : (Real.exp b-Real.exp a)*y=u*(1-Real.exp (a-b)) := by
    dsimp [y]; rw [mul_comm, mul_sub, mul_assoc, ←Real.exp_add, mul_assoc, ←Real.exp_add]
    rw [show -b+b=0 by ring,Real.exp_zero,show -b+a=a-b by ring]; ring
  have hU : u*(1-Real.exp (a-b))≤b-a := by
    have hz : 0≤1-Real.exp (a-b) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hze := mul_le_mul_of_nonneg_right hu.2 hz
    rw [one_mul] at hze
    linarith [Real.add_one_le_exp (a-b)]
  change abs (Real.exp a*F x-Real.exp b*F y)≤_
  rw [show Real.exp a*F x-Real.exp b*F y =
    Real.exp a*(F x-F y)+(Real.exp a-Real.exp b)*F y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg a),
    abs_of_nonpos (sub_nonpos.mpr hE'),neg_sub,abs_of_nonneg (hF _ hy).1]
  have h1 := mul_le_mul_of_nonneg_left (hLip _ hx _ hy) (Real.exp_nonneg a)
  rw [abs_of_nonneg (sub_nonneg.mpr hyx),hcalc] at h1
  have h2 := mul_le_mul_of_nonneg_left (hF _ hy).2 (sub_nonneg.mpr hE')
  rw [hcalc'] at h2
  linarith

theorem dense_support_uniform_scalar_local_dilation (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B : ℝ} (hB : 0<B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0)
    (h : Dense ((AddSubgroup.closure (oddsLawSupport σ) : AddSubgroup ℝ) : Set ℝ))
    {η : ℝ} (hη : 0<η) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (F H : ℝ→ℝ),
      (∀ z∈Icc (0:ℝ) 1,F z∈Icc (0:ℝ) z) →
      (∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,abs (F x-F y)≤abs (x-y)) →
      (∀ t,0≤t →0≤H t) → H 0=0 → Measurable H →
      (∫⁻ t,ENNReal.ofReal (H t) ∂σ)≤ENNReal.ofReal ε →
      (∀ v t : ℝ, v∈Icc (0:ℝ) 1 → 0≤t →
        abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t) →
      ∀ u∈Icc (0:ℝ) 1,∀ w∈Icc (0:ℝ) B,
        abs (Real.exp w*F (u*Real.exp (-w))-F u)≤η := by
  classical
  let d := η/8
  have hd : 0<d := by positivity
  let G := AddSubgroup.closure (oddsLawSupport σ)
  have hcover : Icc (0:ℝ) B⊆⋃ x : G,Metric.ball x.val d := by
    intro w _
    obtain ⟨x,hx,hxw⟩ := h.exists_dist_lt w hd
    exact mem_iUnion.2 ⟨⟨x,hx⟩,hxw⟩
  obtain ⟨S,hs⟩ := isCompact_Icc.elim_finite_subcover (fun x : G=>Metric.ball x.val d)
    (fun _ => Metric.isOpen_ball) hcover
  have hpath (x : G) := physical_signed_word_approximation σ hσ hd
    (generated_is_signed_word x.property)
  choose n P m hP hm hcnt hnear using hpath
  let M : ℝ≥0∞ := ∑ x∈S,m x
  have hM : M≠∞ := ENNReal.sum_ne_top.mpr fun x _=>hm x
  let N : ℕ := ∑ x∈S,n x
  let C := Real.exp ((N:ℝ)*B)
  have hC : 0≤C := Real.exp_nonneg _
  let ε := (η/2)/(1+C*M.toReal)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεm : C*M.toReal*ε≤η/2 := by
    change C*M.toReal*((η/2)/(1+C*M.toReal))≤η/2
    have hp : 0<1+C*M.toReal := by positivity
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith
  refine ⟨ε,hε,?_⟩
  intro F H hF hLip hH hH0 hHm hb hstep u hu w hw
  obtain ⟨x,hx,hwx⟩ := by simpa only [mem_iUnion] using hs hw
  have hwx' : abs (w-x.val)<d := hwx
  let p := P x
  letI : IsProbabilityMeasure p := hP x
  have hmx : m x≤M := Finset.single_le_sum (f:=m) (fun _ _ => zero_le) hx
  have hnx : n x≤N := Finset.single_le_sum (f:=n) (fun _ _ => zero_le) hx
  have hCN : Real.exp (((n x):ℝ)*B)≤C :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hnx) hB.le)
  let D := abs (Real.exp w*F (u*Real.exp (-w))-F u)
  have hloc : ∀ᵐ y ∂p, D≤4*d+C*(∑ j : Fin (n x),H ((y j).2)) := by
    filter_upwards [hnear x] with y hy
    let z := signedPathValue y
    have hwz : abs (w-z)≤d+d := by
      rw [show w-z=(w-x.val)+(x.val-z) by ring]
      exact (abs_add_le _ _).trans (add_le_add hwx'.le hy.2)
    have hsum : 0≤∑ i : Fin (n x),H ((y i).2) :=
      Finset.sum_nonneg fun i _=>hH _ (hy.1 i).1
    by_cases hz : 0≤z
    · have hh := scalar_signed_word_bound F H hH hH0 hstep (n x)
        (fun i=> (y i).1) (fun i=> (y i).2) hy.1 u hu z hz rfl
      have hg := mul_le_mul_of_nonneg_right hCN hsum
      have hγ := scalar_dilation_uniform_in_exponent F hF hLip hu hw.1 hz
      dsimp [D]
      rw [show Real.exp w*F (u*Real.exp (-w))-F u=
        (Real.exp w*F (u*Real.exp (-w))-Real.exp z*F (u*Real.exp (-z)))+
        (Real.exp z*F (u*Real.exp (-z))-F u) by ring]
      exact (abs_add_le _ _).trans (add_le_add (hγ.trans (by linarith)) (hh.trans hg))
    · have hw' : w≤d+d := by
        rw [abs_of_nonneg (by linarith [hw.1,lt_of_not_ge hz] : 0≤w-z)] at hwz
        linarith [lt_of_not_ge hz]
      have hγ := scalar_dilation_uniform_in_exponent F hF hLip hu hw.1 (le_refl (0:ℝ))
      rw [neg_zero,Real.exp_zero,mul_one,one_mul,sub_zero,abs_of_nonneg hw.1] at hγ
      exact hγ.trans (by linarith [mul_nonneg hC hsum])
  have hQ : (∫⁻ y,∑ j : Fin (n x),ENNReal.ofReal (H ((y j).2)) ∂p)≤M*ENNReal.ofReal ε :=
    (count_expectation_finite_signed_path σ p M ((hcnt x).trans (by
      intro U; rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul_left hmx _)) H hHm).trans (mul_le_mul_right hb M)
  have hD : ENNReal.ofReal D ≤ ENNReal.ofReal (4*d)+ENNReal.ofReal C*(∫⁻ y,
      ∑ j : Fin (n x),ENNReal.ofReal (H ((y j).2)) ∂p) := by
    have ha : (∫⁻ _y : PhysicalSignedPath (n x), ENNReal.ofReal (4*d) ∂p) = ENNReal.ofReal (4*d) := by
      rw [lintegral_const,measure_univ,mul_one]
    rw [←ha,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ←lintegral_add_left measurable_const,
      ←mul_one (ENNReal.ofReal D),←measure_univ (μ:=p),←lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hloc,hnear x] with y hy hhy
    have hsum : 0≤∑ i : Fin (n x),H ((y i).2) :=
      Finset.sum_nonneg fun i _=> hH _ (hhy.1 i).1
    apply (ENNReal.ofReal_le_ofReal hy).trans_eq
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hC hsum),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg (fun i _=>hH _ (hhy.1 i).1)]
  apply (ENNReal.ofReal_le_ofReal_iff hη.le).1
  calc
    _ ≤ ENNReal.ofReal (4*d)+ENNReal.ofReal C*(M*ENNReal.ofReal ε) :=
      hD.trans (add_le_add_right (mul_le_mul_right hQ _) _)
    _ = ENNReal.ofReal (4*d+C*M.toReal*ε) := by
      conv_lhs => rw [←ENNReal.ofReal_toReal hM]
      rw [←ENNReal.ofReal_mul ENNReal.toReal_nonneg,←ENNReal.ofReal_mul hC,
        ←ENNReal.ofReal_add (by positivity) (by positivity),mul_assoc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by dsimp [d]; linarith)

#print axioms dense_support_uniform_scalar_local_dilation

theorem scalar_affinity_controls_actual_binary_events
    {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    (hT : ∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val))
    (H : ℝ→ℝ) {K : ℝ}
    (hMajor : ∀ t : ℝ,0≤t → ∀ x y,oddsNumerator T (physicalOddsWeight t) x y≤H t)
    (hs : ∀ F : ℝ→ℝ,F 0=0 → (∀ z∈Icc (0:ℝ) 1,F z∈Icc (0:ℝ) z) →
      (∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,abs (F x-F y)≤abs (x-y)) →
      (∀ v t : ℝ, v∈Icc (0:ℝ) 1 → 0≤t →
        abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t) →
      ∀ v∈Icc (0:ℝ) 1,abs (F v-v*F 1)≤K) :
    ∀ (v : UnitOddsRow) (A : Set Ω), MeasurableSet A →
      abs ((T v).real A-(v.val*(T oddsOne).real A+(1-v.val)*(T oddsZero).real A))≤2*K := by
  obtain ⟨C,hC,hmass,-⟩ := binary_isometry_aligned_cuts T hT
  have hfix (U : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (U x)]
      (hU : ∀ x y,overlapDistance (U x) (U y)=abs (x.val-y.val))
      (S : Set Ω) (hS : MeasurableSet S)
      (hmass' : ∀ x,(U x S).toReal=x.val ∧ (U x Sᶜ).toReal=1-x.val)
      (hMajor' : ∀ t : ℝ,0≤t → ∀ x y,oddsNumerator U (physicalOddsWeight t) x y≤H t)
      {D : Set Ω} (hD : MeasurableSet D) (hDS : D⊆S) (v : UnitOddsRow) :
      abs ((U v).real D-v.val*(U oddsOne).real D)≤K := by
    let F (v : ℝ) := (U (oddsClip v)).real D
    have F0 : F 0=0 := by
      change (U (oddsClip 0)).real D=0
      rw [show oddsClip 0=oddsZero from oddsClip_eq oddsZero]
      exact le_antisymm ((measureReal_mono hDS).trans_eq (hmass' oddsZero).1) measureReal_nonneg
    have hh (v t : ℝ) (hv : v∈Icc (0:ℝ) 1) (ht : 0≤t) :
        abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t := by
      let y : UnitOddsRow := ⟨v,hv⟩
      have hxv : v*Real.exp (-t)∈Icc (0:ℝ) 1 := ⟨mul_nonneg hv.1 (Real.exp_nonneg _),by
        exact (mul_le_mul_of_nonneg_right hv.2 (Real.exp_nonneg _)).trans
          (by rw [one_mul]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))⟩
      let x : UnitOddsRow := ⟨v*Real.exp (-t),hxv⟩
      have hxy : ((physicalOddsWeight t:ℝ≥0):ℝ)*x.val=y.val := by
        change Real.exp t*(v*Real.exp (-t))=v
        rw [mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      change abs (Real.exp t*(U (oddsClip x.val)).real D-(U (oddsClip y.val)).real D)≤H t
      rw [oddsClip_eq x,oddsClip_eq y]
      exact (odds_scale_cut_homogeneity U hS hmass' _ x y hxy hD hDS).trans (hMajor' t ht x y)
    have hFk (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : F r∈Icc (0:ℝ) r := by
      let z : UnitOddsRow := ⟨r,hr⟩
      change (U (oddsClip z.val)).real D∈Icc 0 z.val
      rw [oddsClip_eq z]
      exact ⟨measureReal_nonneg,(measureReal_mono hDS).trans_eq (hmass' z).1⟩
    have hFl (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
        abs (F r-F s)≤abs (r-s) := by
      let z : UnitOddsRow := ⟨r,hr⟩
      let w : UnitOddsRow := ⟨s,hs⟩
      change abs ((U (oddsClip z.val)).real D-(U (oddsClip w.val)).real D)≤abs (z.val-w.val)
      rw [oddsClip_eq z,oddsClip_eq w]
      exact (overlapDistance_abs_real_event (U z) (U w) hD).trans_eq (hU z w)
    have hv := hs F F0 hFk hFl hh v.val v.property
    change abs ((U (oddsClip v.val)).real D-v.val*(U (oddsClip oddsOne.val)).real D)≤K at hv
    rwa [oddsClip_eq v,oddsClip_eq oddsOne] at hv
  intro v A hA
  let U (x : UnitOddsRow) := T (oddsReflect x)
  haveI (x : UnitOddsRow) : IsProbabilityMeasure (U x) := inferInstanceAs (IsProbabilityMeasure (T (oddsReflect x)))
  have hmass' (x : UnitOddsRow) : (U x Cᶜ).toReal=x.val ∧ (U x (Cᶜ)ᶜ).toReal=1-x.val := by
    rw [compl_compl]
    refine ⟨?_,(hmass (oddsReflect x)).1⟩
    change (T (oddsReflect x) Cᶜ).toReal=x.val
    rw [(hmass (oddsReflect x)).2]
    simp [oddsReflect]
  have hmajor' (t : ℝ) (ht : 0≤t) (x y : UnitOddsRow) :
      oddsNumerator U (physicalOddsWeight t) x y≤H t := by
    have hh := hMajor t ht (oddsReflect x) (oddsReflect y)
    unfold oddsNumerator at hh ⊢
    simp only [oddsReflect,sub_sub_cancel] at hh
    rw [add_comm (min _ _) (min _ _)]
    exact hh
  have hU (x y : UnitOddsRow) : overlapDistance (U x) (U y)=abs (x.val-y.val) := by
    change overlapDistance (T (oddsReflect x)) (T (oddsReflect y))=_
    rw [hT,show (oddsReflect x).val-(oddsReflect y).val=-(x.val-y.val) by simp [oddsReflect],abs_neg]
  have h1 := hfix T hT C hC hmass hMajor (hA.inter hC) inter_subset_right v
  have h2 := hfix U hU Cᶜ hC.compl hmass' hmajor' (hA.inter hC.compl) inter_subset_right (oddsReflect v)
  change abs ((T (oddsReflect (oddsReflect v))).real (A∩Cᶜ) -
    (1-v.val)*(T (oddsReflect oddsOne)).real (A∩Cᶜ))≤K at h2
  rw [oddsReflect_involution,show oddsReflect oddsOne=oddsZero by apply Subtype.ext; simp [oddsReflect,oddsOne,oddsZero]] at h2
  have hzero (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) (hs : μ.real S=0)
      {D : Set Ω} (hDS : D⊆S) : μ.real D=0 :=
    le_antisymm ((measureReal_mono hDS).trans_eq hs) measureReal_nonneg
  have h1zero := hzero (T oddsOne) Cᶜ (by simpa [measureReal_def,oddsOne] using (hmass oddsOne).2)
    (inter_subset_right : A∩Cᶜ⊆Cᶜ)
  have h0zero := hzero (T oddsZero) C (hmass oddsZero).1 (inter_subset_right : A∩C⊆C)
  have hsplit (μ : Measure Ω) [IsFiniteMeasure μ] : μ.real A=μ.real (A∩C)+μ.real (A∩Cᶜ) := by
    rw [←measureReal_union (disjoint_left.mpr (fun x hx hx' => hx'.2 hx.2)) (hA.inter hC.compl),
      ←inter_union_distrib_left,union_compl_self,inter_univ]
  rw [hsplit (T v),hsplit (T oddsOne),hsplit (T oddsZero),h1zero,h0zero,add_zero,zero_add]
  rw [show (T v).real (A∩C)+(T v).real (A∩Cᶜ) -
    (v.val*(T oddsOne).real (A∩C)+(1-v.val)*(T oddsZero).real (A∩Cᶜ)) =
    ((T v).real (A∩C)-v.val*(T oddsOne).real (A∩C))+
      ((T v).real (A∩Cᶜ)-(1-v.val)*(T oddsZero).real (A∩Cᶜ)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem dense_support_gives_actual_binary_convergence (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B : ℝ} (hB : 0<B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0)
    (h : Dense ((AddSubgroup.closure (oddsLawSupport σ) : AddSubgroup ℝ) : Set ℝ)) :
    HasActualUniformBinaryConvergence σ := by
  intro η hη
  let q := 1-Real.exp (-B)
  have hq : 0<q := sub_pos.2 (Real.exp_lt_one_iff.mpr (by linarith))
  let δ := η*q/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨e,he,Hs⟩ := dense_support_uniform_scalar_local_dilation σ hB hσ h hδ
  let D := 1+Real.exp B
  have hD : 0<D := by dsimp [D]; positivity
  let ε := e/D
  have hε : 0<ε := div_pos he hD
  refine ⟨ε,hε,?_⟩
  intro Ω _ T _ hT htest
  obtain ⟨C,hC,hmass,-⟩ := binary_isometry_aligned_cuts T hT
  let H (t : ℝ) := maxOddsNumerator T (physicalOddsWeight t)
  have major (t : ℝ) (x y : UnitOddsRow) :
      oddsNumerator T (physicalOddsWeight t) x y≤H t :=
    le_csSup ⟨1,fun n ⟨z,hz⟩ => hz ▸ (pair_odds_bounds T hC hmass _ z.1 z.2).2⟩
      (mem_range_self (x,y))
  have Hnonneg (t : ℝ) : 0≤H t := (pair_odds_bounds T hC hmass (physicalOddsWeight t)
    oddsZero oddsZero).1.trans (major t oddsZero oddsZero)
  have Hzero : H 0=0 := by
    have ht : physicalOddsWeight 0=1 := by apply Subtype.ext; exact Real.exp_zero
    unfold H
    rw [ht,maxOddsNumerator_at_one T hT]
  have Hm : Measurable H := by
    apply (measurable_maxOddsNumerator T hC hmass).comp
    exact (Real.continuous_exp.subtype_mk (fun t => Real.exp_nonneg t)).measurable
  have Hbd : (∫⁻ t,ENNReal.ofReal (H t) ∂σ)≤ENNReal.ofReal (D*ε) := by
    have hh : (∫⁻ t,ENNReal.ofReal (H t) ∂σ)≤
      ∫⁻ t, ENNReal.ofReal D * ENNReal.ofReal (binaryOddsWorstGain T t) ∂σ := by
      apply lintegral_mono_ae
      have hc : ∀ᵐ t ∂σ,t∈Icc (0:ℝ) B := by rwa [ae_iff]
      filter_upwards [hc] with t ht
      have hval : H t=(1+Real.exp t)*binaryOddsWorstGain T t := by
        change H t=(1+Real.exp t)*(H t/(1+Real.exp t))
        rw [mul_div_cancel₀ _ (by positivity)]
      rw [hval,←ENNReal.ofReal_mul hD.le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ?_)
      · exact add_le_add le_rfl (Real.exp_le_exp.2 ht.2)
      · exact div_nonneg (Hnonneg t) (by positivity)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
    exact (hh.trans (mul_le_mul_right htest _)).trans_eq (ENNReal.ofReal_mul hD.le).symm
  have eH : (∫⁻ t,ENNReal.ofReal (H t) ∂σ)≤ENNReal.ofReal e := by
    rwa [show D*ε=e from mul_div_cancel₀ _ hD.ne'] at Hbd
  let J := binaryAffineEndpointMixture T
  have hJ (v : UnitOddsRow) : IsProbabilityMeasure (J v) :=
    binaryAffineEndpointMixture_probability T v
  refine ⟨J,hJ,?_,?_⟩
  · intro x
    change binaryAffineEndpointMixture T x =
      oddsAffinePlusWeight x • binaryAffineEndpointMixture T oddsOne +
        oddsAffineMinusWeight x • binaryAffineEndpointMixture T oddsZero
    rw [(binaryAffineEndpointMixture_endpoints T).1,(binaryAffineEndpointMixture_endpoints T).2]
    rfl
  · intro v
    letI : IsProbabilityMeasure (J v) := hJ v
    apply probability_distance_from_real_events (T v) (J v)
    intro A hA
    have hh := scalar_affinity_controls_actual_binary_events T hT H
      (K:=δ/q) (fun t _ x y => major t x y) (by
        intro F F0 hFk hFl hStep
        exact scalar_local_dilation_to_global_affinity F F0 hB hδ.le
          (fun u w hu hw => Hs F H hFk hFl (fun t _=>Hnonneg t) Hzero Hm eH hStep u hu w hw))
      v A hA
    have hk : 2*(δ/q)=η := by
      dsimp [δ]
      field_simp [hq.ne']
    rw [show J v=binaryAffineEndpointMixture T v from rfl,binaryAffineEndpointMixture,
      measureReal_add_apply,finite_real_scalar,finite_real_scalar]
    change abs ((T v).real A-(v.val*(T oddsOne).real A+(1-v.val)*(T oddsZero).real A))≤η
    rwa [hk] at hh

theorem binary_actual_convergence_iff_dense_support (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B : ℝ} (hB : 0<B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) :
    HasActualUniformBinaryConvergence σ ↔
      Dense ((AddSubgroup.closure (oddsLawSupport σ) : AddSubgroup ℝ) : Set ℝ) :=
  ⟨binary_convergence_requires_dense_support σ hB,
    dense_support_gives_actual_binary_convergence σ hB hσ⟩

#print axioms scalar_affinity_controls_actual_binary_events
#print axioms binary_actual_convergence_iff_dense_support

noncomputable def binaryPositiveLatticeSection {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) (z : ℝ≥0×ℝ≥0) : Measure Ω :=
  z.1 • T oddsOne + z.2 • T oddsZero

theorem binary_endpoint_mixture_is_lattice_section {Ω : Type*} [MeasurableSpace Ω]
    (T : UnitOddsRow→Measure Ω) [∀ x,IsProbabilityMeasure (T x)]
    (hT : ∀ x y,overlapDistance (T x) (T y)=abs (x.val-y.val)) :
    ∃ C : Set Ω, MeasurableSet C ∧
      (∀ x,(T x).real C=x.val ∧ (T x).real Cᶜ=1-x.val) ∧
      (∀ z : ℝ≥0×ℝ≥0,(binaryPositiveLatticeSection T z).real C=z.1 ∧
        (binaryPositiveLatticeSection T z).real Cᶜ=z.2) ∧
      (∀ z w : ℝ≥0×ℝ≥0, binaryPositiveLatticeSection T (z+w)=
        binaryPositiveLatticeSection T z+binaryPositiveLatticeSection T w) ∧
      (∀ (t : ℝ≥0) (z : ℝ≥0×ℝ≥0),binaryPositiveLatticeSection T (t • z)=
        t • binaryPositiveLatticeSection T z) ∧
      (∀ z w : ℝ≥0×ℝ≥0, binaryPositiveLatticeSection T (z⊓w)=
        binaryPositiveLatticeSection T z⊓binaryPositiveLatticeSection T w) ∧
      (∀ z w : ℝ≥0×ℝ≥0, binaryPositiveLatticeSection T (z⊔w)=
        binaryPositiveLatticeSection T z⊔binaryPositiveLatticeSection T w) ∧
      (∀ v : UnitOddsRow,binaryPositiveLatticeSection T
        (oddsAffinePlusWeight v,oddsAffineMinusWeight v)=binaryAffineEndpointMixture T v) := by
  obtain ⟨C,hC,hm,-⟩ := binary_isometry_aligned_cuts T hT
  let J := binaryPositiveLatticeSection T
  have h0 : T oddsZero C=0 := by
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).1 (by simpa [oddsZero] using (hm oddsZero).1)
  have h1 : T oddsOne Cᶜ=0 := by
    have he : (T oddsOne Cᶜ).toReal=0 := by simpa [oddsOne] using (hm oddsOne).2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).1 (by simpa using he)
  have hR₁ : (T oddsOne).restrict C=T oddsOne :=
    Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])
  have hR₀ : (T oddsZero).restrict Cᶜ=T oddsZero :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; change T oddsZero (Cᶜᶜ)=0; rwa [compl_compl])
  have ha (z : ℝ≥0×ℝ≥0) : (J z).restrict C=z.1 • T oddsOne := by
    simp [J,binaryPositiveLatticeSection,hR₁,Measure.restrict_zero_set h0]
  have hb (z : ℝ≥0×ℝ≥0) : (J z).restrict Cᶜ=z.2 • T oddsZero := by
    simp [J,binaryPositiveLatticeSection,hR₀,Measure.restrict_zero_set h1]
  have hrec (z : ℝ≥0×ℝ≥0) : (J z).real C=z.1 ∧ (J z).real Cᶜ=z.2 := by
    constructor
    · rw [measureReal_def,←Measure.restrict_apply_univ (μ:=J z) C,ha,
        Measure.coe_nnreal_smul_apply,measure_univ,mul_one,ENNReal.coe_toReal]
    · rw [measureReal_def,←Measure.restrict_apply_univ (μ:=J z) Cᶜ,hb,
        Measure.coe_nnreal_smul_apply,measure_univ,mul_one,ENNReal.coe_toReal]
  have split_le (p q : Measure Ω) :
      p≤q ↔ p.restrict C≤q.restrict C ∧ p.restrict Cᶜ≤q.restrict Cᶜ := by
    constructor
    · intro h
      exact ⟨Measure.restrict_mono subset_rfl h,Measure.restrict_mono subset_rfl h⟩
    · rintro ⟨hl,hr⟩
      rw [←Measure.restrict_add_restrict_compl hC (μ:=p),←Measure.restrict_add_restrict_compl hC (μ:=q)]
      exact add_le_add hl hr
  have hsmul {a b : ℝ≥0} (h : a≤b) (m : Measure Ω) : a • m≤b • m := by
    intro A
    rw [Measure.coe_nnreal_smul_apply,Measure.coe_nnreal_smul_apply]
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 h) _
  have hmono (z w : ℝ≥0×ℝ≥0) (h : z≤w) : J z≤J w :=
    add_le_add (hsmul h.1 _) (hsmul h.2 _)
  refine ⟨C,hC,?_,hrec,?_,?_,?_,?_,fun _=>rfl⟩
  · intro x
    exact hm x
  · intro z w
    change (z.1+w.1) • T oddsOne+(z.2+w.2) • T oddsZero =
      (z.1 • T oddsOne+z.2 • T oddsZero)+(w.1 • T oddsOne+w.2 • T oddsZero)
    rw [add_smul,add_smul]
    ac_rfl
  · intro t z
    change (t*z.1) • T oddsOne+(t*z.2) • T oddsZero=t • (z.1 • T oddsOne+z.2 • T oddsZero)
    rw [smul_add,mul_smul,mul_smul]
  · intro z w
    apply le_antisymm (le_inf (hmono _ _ inf_le_left) (hmono _ _ inf_le_right))
    have hl := (split_le _ (J z)).1 (inf_le_left : J z⊓J w≤J z)
    have hr := (split_le _ (J w)).1 (inf_le_right : J z⊓J w≤J w)
    rw [ha,hb] at hl hr
    apply (split_le _ _).2
    rw [ha,hb]
    change (J z⊓J w).restrict C≤min z.1 w.1 • T oddsOne ∧
      (J z⊓J w).restrict Cᶜ≤min z.2 w.2 • T oddsZero
    exact ⟨(le_total z.1 w.1).elim (fun h=> (min_eq_left h).symm ▸ hl.1)
        (fun h=> (min_eq_right h).symm ▸ hr.1),
      (le_total z.2 w.2).elim (fun h=> (min_eq_left h).symm ▸ hl.2)
        (fun h=> (min_eq_right h).symm ▸ hr.2)⟩
  · intro z w
    apply le_antisymm ?_ (sup_le (hmono _ _ le_sup_left) (hmono _ _ le_sup_right))
    have hl := (split_le (J z) _).1 (le_sup_left : J z≤J z⊔J w)
    have hr := (split_le (J w) _).1 (le_sup_right : J w≤J z⊔J w)
    rw [ha,hb] at hl hr
    apply (split_le _ _).2
    rw [ha,hb]
    change max z.1 w.1 • T oddsOne≤(J z⊔J w).restrict C ∧
      max z.2 w.2 • T oddsZero≤(J z⊔J w).restrict Cᶜ
    exact ⟨(le_total z.1 w.1).elim (fun h=> (max_eq_right h).symm ▸ hr.1)
        (fun h=> (max_eq_left h).symm ▸ hl.1),
      (le_total z.2 w.2).elim (fun h=> (max_eq_right h).symm ▸ hr.2)
        (fun h=> (max_eq_left h).symm ▸ hl.2)⟩

#print axioms binary_endpoint_mixture_is_lattice_section

/-- Literal numbered theorem, including the two actual binary stability clauses.
The statement holds even without the book's extra positive-mass-away-from-zero
assumption. As usual, AddSubgroup.closure is algebraic generation, not
topological closure. -/
theorem printed_theorem_12_4_4 (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (B : ℝ) (hB : 0<B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) :
    (∀ (z : ℝ≥0∞),0<z → distributedOddsRate σ B z=
      ⨆ w : Icc (0:ℝ) B,supportedFinitePathScore σ B w.val z) ∧
    (HasLinearDistributedOddsRate σ B ↔
      ∀ E : Set ℝ, MeasurableSet E → σ Eᶜ=0 → AddSubgroup.closure E=⊤) ∧
    ((∀ E : Set ℝ, MeasurableSet E → σ Eᶜ=0 → AddSubgroup.closure E=⊤) ↔
      HasNonzeroACSignedCoupling σ) ∧
    (HasActualUniformBinaryLinearRate σ ↔ HasLinearDistributedOddsRate σ B) ∧
    (HasActualUniformBinaryConvergence σ ↔
      Dense ((AddSubgroup.closure (oddsLawSupport σ) : AddSubgroup ℝ) : Set ℝ)) := by
  obtain ⟨h₁,h₂⟩ := printed_linear_odds_additive_subgroups σ B hB hσ
  refine ⟨?_,h₁,h₂,(binary_actual_linear_rate_iff_ac_coupling σ hB hσ).trans
    (h₁.trans h₂).symm,binary_actual_convergence_iff_dense_support σ hB hσ⟩
  intro z hz
  unfold distributedOddsRate
  exact congrArg iSup (funext (fun w => oddsStepScore_is_literal_supported_finite_path σ B w.val hB.le z hz))

#print axioms printed_theorem_12_4_4

end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
