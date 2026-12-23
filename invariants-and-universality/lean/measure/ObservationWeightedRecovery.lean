
module
public import ObservationRankComponents
import all ObservationRankComponents
public import AdditionalMomentConstraints
import all AdditionalMomentConstraints
public import PurificationSequences
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology
open InvariantsAndUniversality.MeasureExtensions InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators Topology
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

section WeightedFibre
variable {S V Y : Type*} [MeasurableSpace S] [MeasurableSpace V]
variable (P : Y→Measure S) {q : S→V} (hq : Measurable q)

abbrev ObservationFibre (ν : Measure V) :=
  {ρ : FiniteMeasure S // CountablyGeneratedAC P ρ.1 ∧ ρ.1.map q=ν}

def observationFibreLaw (ν : Measure V) (ρ : ObservationFibre P (q:=q) ν) : Measure S := ρ.1.1

instance (ν : Measure V) (ρ : ObservationFibre P (q:=q) ν) :
    IsFiniteMeasure (observationFibreLaw P ν ρ) := ρ.1.2

theorem observationFibre_complete (ν : Measure V) :
    GeneratedCompleteLiftFamily (observationFibreLaw P (q:=q) ν) q ν := by
  intro ρ hf hG hqρ
  exact ⟨⟨⟨ρ,hf⟩,hG.of_generators (fun i => i.2.1),hqρ⟩,rfl⟩

theorem observationFibre_nonempty (ν : Measure V) (h : PositiveObservationImage P q ν) :
    Nonempty (ObservationFibre P (q:=q) ν) := by
  obtain ⟨ρ,hρ,hqρ⟩ := h
  exact ⟨⟨ρ,hρ,hqρ⟩⟩

include hq in
theorem observationFibre_partial_in_band {ν : Measure V}
    (d : ObservationFibre P (q:=q) ν) (a : Measure S) (hA : CountablyGeneratedAC P a)
    (hM : a.map q≤ν) : CountablyGeneratedAC (observationFibreLaw P (q:=q) ν) a := by
  letI : IsFiniteMeasure d.1.1 := d.1.2
  letI : IsFiniteMeasure ν := d.2.2 ▸ inferInstanceAs (IsFiniteMeasure (d.1.1.map q))
  let δ := ν-a.map q
  letI : IsFiniteMeasure (a.map q) := isFiniteMeasure_of_le _ hM
  obtain ⟨b,hb,hMap⟩ := observationSubLift hq (observationFibreLaw P ν d) δ
    (Measure.sub_le.trans_eq d.2.2.symm)
  let c := b+a
  have hc : c.map q=ν := by
    rw [show c=b+a from rfl,Measure.map_add _ _ hq,hMap,Measure.sub_add_cancel_of_le hM]
  letI : IsFiniteMeasure c := measure_solidHull_finite hq hc.le
  let D : ObservationFibre P (q:=q) ν := ⟨⟨c,inferInstance⟩,(d.2.1.mono hb).add hA,hc⟩
  exact (CountablyGeneratedAC.generator (observationFibreLaw P ν) D).mono (Measure.le_add_left le_rfl)

include hq in
theorem lift_weighted_observation_has_unweighted_extension {ν : Measure V} [IsFiniteMeasure ν]
    (ρ₀ : ObservationFibre P (q:=q) ν) (w : V→ℝ≥0∞) (hw : Measurable w)
    (hFin : ∀ᵐ v ∂ν, w v≠∞) (a : ObservationFibre P (q:=q) (ν.withDensity w)) :
    ∃ b : ObservationFibre P (q:=q) ν,
      (observationFibreLaw P ν b).withDensity (w∘q)=observationFibreLaw P (ν.withDensity w) a := by
  let A := {v | 0<w v}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hw
  let a₀ := observationFibreLaw P (ν.withDensity w) a
  let c := a₀.withDensity (w⁻¹∘q)
  let d := (observationFibreLaw P ν ρ₀).restrict (q ⁻¹' Aᶜ)
  have hImg : c.map q=ν.restrict A := by
    change (a₀.withDensity (w⁻¹∘q)).map q=_
    rw [density_map_comp hq _ hw.inv,show a₀.map q=ν.withDensity w from a.2.2,← withDensity_mul _ hw hw.inv]
    have he : w*w⁻¹ =ᵐ[ν] (A.indicator (1:V→ℝ≥0∞)) := by
      filter_upwards [hFin] with x hx
      change w x*(w x)⁻¹=(A.indicator (1:V→ℝ≥0∞)) x
      by_cases h : x∈A
      · rw [indicator_of_mem h,Pi.one_apply,ENNReal.mul_inv_cancel h.ne' hx]
      · have hz : w x=0 := nonpos_iff_eq_zero.mp (le_of_not_gt h)
        rw [hz,zero_mul,indicator_of_notMem h]
    rw [withDensity_congr_ae he,withDensity_indicator hA,← restrict_withDensity hA,withDensity_one]
  have hDr : d.map q=ν.restrict Aᶜ := by
    unfold d
    rw [← Measure.restrict_map hq hA.compl,show (observationFibreLaw P ν ρ₀).map q=ν from ρ₀.2.2]
  let b := c+d
  have hb : b.map q=ν := by
    rw [show b=c+d from rfl,Measure.map_add _ _ hq,hImg,hDr,Measure.restrict_add_restrict_compl hA]
  letI : IsFiniteMeasure b := measure_solidHull_finite hq hb.le
  have hB : CountablyGeneratedAC P b := (countablyGeneratedAC_of_absCont a.2.1
    (withDensity_absolutelyContinuous _ _)).add (ρ₀.2.1.mono Measure.restrict_le_self)
  refine ⟨⟨⟨b,inferInstance⟩,hB,hb⟩,?_⟩
  have hac : ν.withDensity w ≪ν := withDensity_absolutelyContinuous _ _
  have hPos : ∀ᵐ v ∂ν.withDensity w, w v≠0 := by
    apply ae_iff.mpr
    have hm : MeasurableSet {v | w v=0} := measurableSet_eq_fun hw measurable_const
    simp only [not_not]
    rw [withDensity_apply _ hm]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_restrict_mem hm)
  have hF : ∀ᵐ s ∂a₀, (w (q s))⁻¹*w (q s)=1 := by
    have hF' : ∀ᵐ v ∂(a₀.map q), w v≠0 ∧ w v≠∞ := by
      rw [show a₀.map q=ν.withDensity w from a.2.2]
      exact hPos.and (hac.ae_le hFin)
    exact (ae_of_ae_map hq.aemeasurable hF').mono (fun _ h => ENNReal.inv_mul_cancel h.1 h.2)
  have hc : c.withDensity (w∘q)=a₀ := by
    unfold c
    rw [← withDensity_mul _ (hw.inv.comp hq) (hw.comp hq)]
    exact (withDensity_congr_ae (show (w⁻¹ ∘ q)*(w ∘ q)=ᵐ[a₀] (1:S→ℝ≥0∞) from hF)).trans
      withDensity_one
  have hd : d.withDensity (w∘q)=0 := by
    have h' : ∀ᵐ s ∂d, (w∘q) s=0 := (ae_restrict_mem (hq hA.compl)).mono
      (fun _ h => nonpos_iff_eq_zero.mp (le_of_not_gt h))
    exact (withDensity_congr_ae (show (w∘q)=ᵐ[d] (0:S→ℝ≥0∞) from h')).trans withDensity_zero
  change (c+d).withDensity (w∘q)=a₀
  rw [withDensity_add_measure,hc,hd,add_zero]

#print axioms observationFibre_partial_in_band
#print axioms lift_weighted_observation_has_unweighted_extension
end WeightedFibre

section WeightedDomination
variable {S V Y : Type*} [MeasurableSpace S] [MeasurableSpace V]
variable (P : Y→Measure S) {q : S→V} (hq : Measurable q)

theorem withDensity_mono_reference {a b : Measure S} (h : a ≤ b) (w : S → ℝ≥0∞) :
    a.withDensity w ≤ b.withDensity w := by
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [withDensity_apply _ hE,withDensity_apply _ hE]
  exact lintegral_mono' (Measure.restrict_mono_measure h _) le_rfl

include hq in
theorem weighted_observation_restrict_map {ν : Measure V} {a : Measure S} {E : Set V}
    (hE : MeasurableSet E) (hA : a.map q = ν.restrict E)
    (w : V→ℝ≥0∞) (hw : Measurable w) :
    (a.withDensity (w ∘ q)).map q = (ν.withDensity w).restrict E := by
  rw [density_map_comp hq _ hw,hA,restrict_withDensity hE]

variable {ν : Measure V} [IsFiniteMeasure ν] (d : ObservationFibre P (q:=q) ν)
variable {w : V→ℝ≥0∞} (hw : Measurable w) (hwf : ∀ᵐ v ∂ν, w v ≠ ∞)
variable {L U : Set V} {N : V→ℕ}
variable (M : DominationModel (observationFibreLaw P (q:=q) ν) q ν L U N)

include hq in
def weightedObservationBase (hfin : IsFiniteMeasure (ν.withDensity w)) :
    ObservationFibre P (q:=q) (ν.withDensity w) := by
  let c := (observationFibreLaw P ν d).withDensity (w∘q)
  have hc : c.map q=ν.withDensity w := by
    unfold c
    rw [density_map_comp hq _ hw,show (observationFibreLaw P ν d).map q=ν from d.2.2]
  letI : IsFiniteMeasure (ν.withDensity w) := hfin
  letI : IsFiniteMeasure c := measure_solidHull_finite hq hc.le
  exact ⟨⟨c,inferInstance⟩,countablyGeneratedAC_of_absCont d.2.1
    (withDensity_absolutelyContinuous _ _),hc⟩

include hq hw hwf in
def weightedObservationModel (hfin : IsFiniteMeasure (ν.withDensity w)) :
    DominationModel (observationFibreLaw P (q:=q) (ν.withDensity w)) q (ν.withDensity w) L U N := by
  let d' := weightedObservationBase P hq d hw hfin
  have hGenerated {a : Measure S} (hG : CountablyGeneratedAC (observationFibreLaw P (q:=q) ν) a)
      (ha : a.map q≤ν) :
      CountablyGeneratedAC (observationFibreLaw P (q:=q) (ν.withDensity w)) (a.withDensity (w∘q)) := by
    apply observationFibre_partial_in_band P hq d'
    · exact countablyGeneratedAC_of_absCont (hG.of_generators (fun i => i.2.1))
        (withDensity_absolutelyContinuous _ _)
    · rw [density_map_comp hq _ hw]
      exact withDensity_mono_reference ha _
  refine ⟨M.measurableL,M.measurableU,M.measurableN,?_,?_,?_,M.diffuseCarrier,M.diffuseMeasurable,
    M.diffuseDisjoint,fun j => (M.diffuseRow j).withDensity (w∘q),?_⟩
  · rw [restrict_withDensity M.measurableL]
    exact (withDensity_absolutelyContinuous _ _).ae_le M.positiveN
  · rw [restrict_withDensity M.measurableL.compl,restrict_withDensity M.measurableU,M.complements]
  · refine ⟨M.simplex.carrier,M.simplex.measurableCarrier,M.simplex.disjoint,
      fun j => (M.simplex.row j).withDensity (w∘q),?_,?_,?_,?_,?_,?_⟩
    · intro j
      exact hGenerated (M.simplex.generated j) ((M.simplex.marginal j).trans_le Measure.restrict_le_self)
    · intro j
      exact (withDensity_absolutelyContinuous _ _) (M.simplex.supported j)
    · intro j
      exact weighted_observation_restrict_map hq (M.measurableL.inter
        (measurableSet_lt measurable_const M.measurableN)) (M.simplex.marginal j) w hw
    · intro j C hC
      obtain ⟨E,hE,hCE⟩ := M.simplex.trace j C hC
      exact ⟨E,hE,(withDensity_absolutelyContinuous _ _).ae_le hCE⟩
    · intro a j
      obtain ⟨b,hb⟩ := lift_weighted_observation_has_unweighted_extension P hq d w hw hwf a
      rw [← hb,restrict_withDensity (M.simplex.measurableCarrier j)]
      exact withDensity_mono_reference (M.simplex.originalDomination b j) _
    · intro a ha
      apply M.simplex.decompose
      refine ha.of_generators fun b => ?_
      obtain ⟨c,hc⟩ := lift_weighted_observation_has_unweighted_extension P hq d w hw hwf b
      rw [← hc]
      exact countablyGeneratedAC_of_absCont (CountablyGeneratedAC.generator _ c)
        (withDensity_absolutelyContinuous _ _)
  · intro i
    have h := M.diffuseSpec i
    exact ⟨⟨hGenerated h.1.1 (h.1.2.trans_le Measure.restrict_le_self),
      weighted_observation_restrict_map hq M.measurableU h.1.2 w hw⟩,
      (withDensity_absolutelyContinuous _ _) h.2⟩

include hq hw hwf in
theorem weightedObservationModel_uniform (hfin : IsFiniteMeasure (ν.withDensity w)) :
    (weightedObservationModel P hq d hw hwf M hfin).uniformLaw =
      M.uniformLaw.withDensity (w∘q) := by
  rw [DominationModel.uniformLaw,DominationModel.uniformLaw,withDensity_sum]
  apply congrArg Measure.sum
  funext j
  unfold finiteRowDensityLaw
  change ((M.simplex.row j).withDensity (w∘q)).withDensity (finiteUniformWeight N j ∘ q) =
    ((M.simplex.row j).withDensity (finiteUniformWeight N j ∘ q)).withDensity (w∘q)
  rw [← withDensity_mul _ (hw.comp hq) ((finiteUniformWeight_measurable M.measurableN j).comp hq),
    ← withDensity_mul _ ((finiteUniformWeight_measurable M.measurableN j).comp hq) (hw.comp hq),mul_comm]

include hq hw hwf in
theorem weightedObservationModel_center (hfin : IsFiniteMeasure (ν.withDensity w))
    (hU : (observationFibreLaw P ν d).restrict (q⁻¹'L)=M.uniformLaw) :
    let d' := weightedObservationBase P hq d hw hfin
    let M' := weightedObservationModel P hq d hw hwf M hfin
    liftRadiusAt (observationFibreLaw P (q:=q) (ν.withDensity w)) (observationFibreLaw P (ν.withDensity w) d')
      = M'.radius.toReal ∧
    ∀ a : ObservationFibre P (q:=q) (ν.withDensity w), M'.radius.toReal ≤
      liftRadiusAt (observationFibreLaw P (q:=q) (ν.withDensity w)) (observationFibreLaw P (ν.withDensity w) a) := by
  letI : IsFiniteMeasure (ν.withDensity w) := hfin
  let d' := weightedObservationBase P hq d hw hfin
  letI : Nonempty (ObservationFibre P (q:=q) (ν.withDensity w)) := ⟨d'⟩
  let M' := weightedObservationModel P hq d hw hwf M hfin
  have hP (a : ObservationFibre P (q:=q) (ν.withDensity w)) :
      (observationFibreLaw P (ν.withDensity w) a).map q=ν.withDensity w := a.2.2
  have hF := observationFibre_complete P (q:=q) (ν.withDensity w)
  change liftRadiusAt _ (observationFibreLaw P _ d') = M'.radius.toReal ∧ _
  refine ⟨(M'.metric_center_exact hq hP hF d').2.mpr ?_,
    fun a => (M'.metric_center_exact hq hP hF a).1⟩
  change ((observationFibreLaw P ν d).withDensity (w∘q)).restrict (q⁻¹'L)=M'.uniformLaw
  rw [restrict_withDensity (hq M.measurableL),hU,weightedObservationModel_uniform]

#print axioms weightedObservationModel_center
end WeightedDomination

section VerticalObservationRank
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable {P : Y→Measure S} {p : S→X} {q : S→V} {t : V→X} {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)
variable (hP : ∀ i,(P i).map p=μ)

include hp hP in
theorem generated_base_mass_ac (a : Measure S) (ha : CountablyGeneratedAC P a) :
    a.map p≪μ := by
  obtain ⟨J,_,hA⟩ := ha
  have he := hA.map hp
  rw [Measure.map_sum hp.aemeasurable] at he
  refine he.trans (Measure.AbsolutelyContinuous.mk fun E hE hz => ?_)
  rw [Measure.sum_apply _ hE]
  exact ENNReal.tsum_eq_zero.mpr fun i => by rw [hP i.1,hz]

include hp hq ht hpt hP in
theorem common_observation_carried_rank {n : ℕ} (R : ObservationRankProfile P p q μ)
    (ν : Measure V) [IsFiniteMeasure ν] (u : Fin (n+1) → Measure S)
    [∀ i, IsFiniteMeasure (u i)] (hU : ∀ i, CountablyGeneratedAC P (u i))
    (hD : Pairwise (fun i j => u i ⟂ₘ u j)) (hQ : ∀ i,(u i).map q=ν) :
    ν (t⁻¹'(R.levels (n+1))ᶜ)=0 := by
  let A := R.levels (n+1)
  have hA : MeasurableSet A := (R.witness _).1
  let β := ν.map t
  have hβ : β=(u 0).map p := by rw [hpt,← Measure.map_map ht hq,hQ]
  have hAc : β≪μ := hβ.symm ▸ generated_base_mass_ac hp hP (u 0) (hU 0)
  let γ := β⊓μ
  have hγ : γ≪β := Measure.absolutelyContinuous_of_le inf_le_left
  have hβγ : β≪γ := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hz => ?_
    have hz' : γ.restrict E=0 := Measure.restrict_eq_zero.mpr hz
    have hs : β.restrict E ⟂ₘ μ.restrict E := by
      rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff]
      exact (finite_measure_restrict_meet β μ hE).symm.trans hz'
    have hT := hs.measurableSet_nullSet
    have h0 := (hAc.restrict E) hs.measure_compl_nullSet
    have hTot := measure_add_measure_compl (μ:=β.restrict E) hT
    rw [hs.measure_nullSet,h0,add_zero] at hTot
    exact Measure.restrict_eq_zero.mp (Measure.measure_univ_eq_zero.mp hTot.symm)
  let w := γ.rnDeriv β
  have hw : Measurable w := Measure.measurable_rnDeriv _ _
  let v (i : Fin (n+1)) := (u i).withDensity (w∘p)
  have hV (i) : v i≤u i := by
    have he : ∀ᵐ x ∂((u i).map p), w x≤1 := by
      rw [hpt,← Measure.map_map ht hq,hQ]
      exact Measure.rnDeriv_le_one_of_le inf_le_left
    exact (withDensity_mono (ae_of_ae_map hp.aemeasurable he)).trans_eq withDensity_one
  letI (i : Fin (n+1)) : IsFiniteMeasure (v i) := isFiniteMeasure_of_le _ (hV i)
  let δ := ν.withDensity (w∘t)
  have hδ (i) : (v i).map q=δ := by
    unfold v δ
    rw [hpt, ← Function.comp_assoc,density_map_comp hq _ (hw.comp ht),hQ]
  have htδ : δ.map t=γ := by
    unfold δ
    rw [density_map_comp ht _ hw,Measure.withDensity_rnDeriv_eq _ _ hγ]
  have hGp := normalized_common_observation_patch hp hq ht hpt v
    (fun i => (hU i).mono (hV i)) (fun i j hij => (hD hij).mono (hV i) (hV j))
    δ hδ (htδ.trans_le inf_le_right)
  let B := originalCellDensitySupport p (v 0) μ
  have hB : MeasurableSet B := hGp.1
  have hZero : μ (B\A)=0 := R.maximal _ B hGp
  have hMap : (v 0).map p=γ := by rw [hpt,← Measure.map_map ht hq,hδ,htδ]
  have hCarrier : γ Bᶜ=0 := hMap ▸ originalCellDensitySupport_carries (p:=p) (v 0) μ
    (hMap.trans_le inf_le_right)
  have hγzero : γ Aᶜ=0 := by
    apply nonpos_iff_eq_zero.mp
    refine (measure_mono (show Aᶜ⊆(B\A)∪Bᶜ from by
      intro x hx
      by_cases h : x∈B
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr h)).trans ((measure_union_le _ _).trans_eq ?_)
    rw [(show γ (B\A)=0 from (Measure.absolutelyContinuous_of_le inf_le_right) hZero),hCarrier,add_zero]
  rw [← Measure.map_apply ht hA.compl]
  exact hβγ hγzero

include hp hq ht hpt hP in
theorem observation_vertical_rank {ν : Measure V} [IsFiniteMeasure ν]
    (R : ObservationRankProfile P p q μ) (D : ℕ→Set V)
    (hD : ∀ n, ObservationRankLevel (observationFibreLaw P (q:=q) ν)
      q ν {C | MeasurableSet C} n (D n)) :
    ∀ᵐ v ∂ν, dominationRank D v≤dominationRank R.levels (t v) := by
  have hI (n : ℕ) : ∀ᵐ v ∂ν, v∈D (n+1) → t v∈R.levels (n+1) := by
    let A := t⁻¹' R.levels (n+1)
    let B := D (n+1)\A
    have hB : MeasurableSet B := (hD (n+1)).1.diff (ht (R.witness _).1)
    apply ae_iff.mpr
    change ν {x | ¬(x∈D (n+1) → t x∈R.levels (n+1))}=0
    simp only [not_imp]
    change ν B=0
    by_contra hPos
    have h : 0<ν (B∩D (n+1)) := by
      rw [inter_eq_left.mpr sdiff_subset]
      exact bot_lt_iff_ne_bot.mpr hPos
    obtain ⟨E,hEB,hmE,hEpos,C,hCm,hCd,hRows⟩ := ((hD (n+1)).2 B hB).mp h
    choose a ha hs using hRows
    letI (i : Fin (n+1)) : IsFiniteMeasure (a i) := measure_solidHull_finite hq
      ((ha i).2.trans_le Measure.restrict_le_self)
    have hSing : Pairwise (fun i j => a i ⟂ₘ a j) := by
      intro i j hij
      refine ⟨C j,hCm j,measure_mono_null ?_ (hs i),hs j⟩
      exact fun x hx hy => disjoint_left.mp (hCd hij) hy hx
    have hz := common_observation_carried_rank hp hq ht hpt hP R (ν.restrict E) a
      (fun i => (ha i).1.of_generators (fun j => j.2.1)) hSing (fun i => (ha i).2)
    rw [Measure.restrict_apply (ht (R.witness (n+1)).1.compl),preimage_compl] at hz
    change ν (Aᶜ∩E)=0 at hz
    have hSub : E⊆Aᶜ := fun x h => (hEB h).2
    rw [inter_eq_right.mpr hSub] at hz
    exact hEpos.ne' hz
  filter_upwards [ae_all_iff.mpr hI] with v hv
  unfold dominationRank
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases h : v∈D (i+1)
  · simp [h,hv i h]
  · simp [h]

#print axioms observation_vertical_rank
end VerticalObservationRank

end
end InvariantsAndUniversality.MeasureGeometry
