
module
public import CompactDisagreement
import all CompactDisagreement
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import all MinimaxRecovery
public import AdditionalMomentConstraints
import all AdditionalMomentConstraints
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators Topology symmDiff
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

section CutNetwork
variable {S X Y I : Type*}
variable [TopologicalSpace S] [T2Space S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (P : Y→ActualNarrowRadonLaw S) (p : C(S,X))
variable (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
variable (hP : ∀ i,(actualNarrowFamily P i).map p=μ) (hFull : GeneratedCompleteLiftFamily (actualNarrowFamily P) p μ)

def actualBoundary : Set (ActualNarrowRadonLaw S) :=
  {z | LiftRangeMidpointExtreme z.law (actualNarrowFamily P)}

def IsRelativeIndexedNetwork {Z : Type*} [TopologicalSpace Z] (D : Set Z) (N : I→Set Z) : Prop :=
  ∀ z∈D, ∀ U : Set Z, IsOpen U → z∈U → ∃ i, z∈N i ∧ N i⊆U

abbrev ActualMeasuredSubcut (D : Set X) := {E : Set X // MeasurableSet E ∧ E⊆D}

include hP hFull in
theorem radical_base_cut_paste (a b : TraceLiftIndex (actualNarrowFamily P) p)
    (E : Set X) (hE : MeasurableSet E) :
    ∃ j : TraceLiftIndex (actualNarrowFamily P) p,
      (P j.1).law=(P a.1).law.restrict (p⁻¹'E)+(P b.1).law.restrict (p⁻¹'Eᶜ) := by
  let r := (P a.1).law.restrict (p⁻¹'E)+(P b.1).law.restrict (p⁻¹'Eᶜ)
  have hM : r.map p=μ := by
    unfold r
    rw [Measure.map_add _ _ p.continuous.measurable,
      ← Measure.restrict_map p.continuous.measurable hE,← Measure.restrict_map p.continuous.measurable hE.compl,
      show (P a.1).law.map p=μ from hP a.1,show (P b.1).law.map p=μ from hP b.1,
      Measure.restrict_add_restrict_compl hE]
  have hG : CountablyGeneratedAC (actualNarrowFamily P) r :=
    ((CountablyGeneratedAC.generator (actualNarrowFamily P) a.1).mono Measure.restrict_le_self).add
    ((CountablyGeneratedAC.generator (actualNarrowFamily P) b.1).mono Measure.restrict_le_self)
  letI : IsFiniteMeasure r := measure_solidHull_finite p.continuous.measurable hM.le
  obtain ⟨j,hj⟩ := hFull r hG hM
  have he : (P j).law=r := hj
  have hE' := p.continuous.measurable hE
  have hL : r.restrict (p⁻¹'E)=(P a.1).law.restrict (p⁻¹'E) := by
    dsimp only [r]
    rw [Measure.restrict_add,Measure.restrict_restrict hE',Measure.restrict_restrict hE',
      inter_self,← preimage_inter,inter_compl_self,preimage_empty,Measure.restrict_empty,add_zero]
  have hR : r.restrict (p⁻¹'Eᶜ)=(P b.1).law.restrict (p⁻¹'Eᶜ) := by
    dsimp only [r]
    have hEC : MeasurableSet (p⁻¹'Eᶜ) := p.continuous.measurable hE.compl
    rw [Measure.restrict_add,Measure.restrict_restrict hEC,Measure.restrict_restrict hEC]
    simp only [← preimage_inter,compl_inter_self,preimage_empty,Measure.restrict_empty,inter_self,zero_add]
  have hz := eventTrace_glue_complementary_base_cuts p.continuous.measurable r hE
    (hL.symm ▸ EventTrace.measure_restrict a.2 _) (hR.symm ▸ EventTrace.measure_restrict b.2 _)
  exact ⟨⟨j,hj.symm ▸ hz⟩,he⟩

theorem actual_base_cut_observed_on_marker (a b : ActualNarrowRadonLaw S) (D E F : Set X)
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (eD : E⊆D) (_fD : F⊆D)
    (ha : a.law.map p=μ) (hs : a.law.restrict (p⁻¹'D) ⟂ₘ b.law.restrict (p⁻¹'D)) :
    let C := hs.nullSetᶜ
    (a.law.restrict (p⁻¹'F)+b.law.restrict (p⁻¹'Fᶜ)) (C∩p⁻¹'E)=μ (F∩E) := by
  let C := hs.nullSetᶜ
  have hC : MeasurableSet C := hs.measurableSet_nullSet.compl
  have hCD : MeasurableSet (p⁻¹'D) := p.continuous.measurable hD
  have hNullA : a.law (Cᶜ∩p⁻¹'D)=0 := by
    have h := hs.measure_nullSet
    simpa only [Measure.restrict_apply hs.measurableSet_nullSet,compl_compl,C] using h
  have hNullB : b.law (C∩p⁻¹'D)=0 := by
    have h := hs.measure_compl_nullSet
    rwa [Measure.restrict_apply hC] at h
  have hZ : b.law ((C∩p⁻¹'E)∩p⁻¹'Fᶜ)=0 :=
    measure_mono_null (show (C∩p⁻¹'E)∩p⁻¹'Fᶜ⊆C∩p⁻¹'D from
      fun _ h => ⟨h.1.1,eD h.1.2⟩) hNullB
  have hSame : (C∩p⁻¹'E)∩p⁻¹'F =ᵐ[a.law] p⁻¹'(F∩E) := by
    have hAway : ∀ᵐ x ∂a.law,x∉Cᶜ∩p⁻¹'D := ae_iff.mpr
      (by simpa only [not_not,Set.ofPred_mem_eq] using hNullA)
    exact hAway.mono fun x h => propext
      ⟨fun h => ⟨h.2,h.1.2⟩,
        fun h' => ⟨⟨not_not.mp (fun hn => h ⟨hn,eD h'.2⟩),h'.2⟩,h'.1⟩⟩
  change (a.law.restrict (p⁻¹'F)+b.law.restrict (p⁻¹'Fᶜ)) (C∩p⁻¹'E)=_
  rw [Measure.add_apply,Measure.restrict_apply (hC.inter (p.continuous.measurable hE)),
    Measure.restrict_apply (hC.inter (p.continuous.measurable hE)),hZ,add_zero,measure_congr hSame,
    ← Measure.map_apply p.continuous.measurable (hF.inter hE),ha]

theorem event_read_dom_continuous (d : Measure S) [IsFiniteMeasure d] [d.Regular]
    (E : Set S) (hE : MeasurableSet E) :
    ContinuousOn (fun m : ActualNarrowRadonLaw S => m.law.real E) {m | m.law≤d} := by
  have h := narrow_weighted_cut_read_continuous (ContinuousMap.id S) d
    {m : ActualNarrowRadonLaw S | m.law≤d} (fun a ha => by change a.law.map id≤d; rwa [Measure.map_id])
    E hE (1:C(S,ℝ))
  simpa only [ContinuousMap.coe_id,preimage_id,ContinuousMap.one_apply,setIntegral_const,smul_eq_mul,mul_one] using h

include hP hFull in
theorem compact_boundary_network_subcut_density
    (D : Set X) (hD : MeasurableSet D) (a b : TraceLiftIndex (actualNarrowFamily P) p)
    (hSing : (P a.1).law.restrict (p⁻¹'D) ⟂ₘ (P b.1).law.restrict (p⁻¹'D))
    (N : I→Set (ActualNarrowRadonLaw S)) (hN : IsRelativeIndexedNetwork (actualBoundary P) N) :
    ∃ B : I→ActualMeasuredSubcut D, ∀ E : ActualMeasuredSubcut D, ∀ ε : ℝ, 0<ε →
      ∃ i, μ.real (E.1∆(B i).1)<ε := by
  classical
  have E0 : ActualMeasuredSubcut D := ⟨∅,MeasurableSet.empty,empty_subset _⟩
  choose row hRow using fun E : ActualMeasuredSubcut D => radical_base_cut_paste P p μ hP hFull a b E.1 E.2.1
  let L := (P a.1).law+(P b.1).law
  let F := {m : ActualNarrowRadonLaw S | m.law≤L}
  let C := hSing.nullSetᶜ
  letI : L.InnerRegular := inferInstance
  letI : IsFiniteMeasure L := inferInstance
  letI : L.Regular := inferInstance
  have hDom (E : ActualMeasuredSubcut D) : P (row E).1∈F := by
    change (P (row E).1).law≤L
    rw [hRow E]
    exact add_le_add Measure.restrict_le_self Measure.restrict_le_self
  have hMark (E T : ActualMeasuredSubcut D) :
      ((P (row T).1).law) (C∩p⁻¹'E.1)=μ (T.1∩E.1) := by
    rw [hRow T]
    exact actual_base_cut_observed_on_marker p μ (P a.1) (P b.1) D E.1 T.1 hD E.2.1 T.2.1 E.2.2 T.2.2
      (hP a.1) hSing
  have hMarkR (E T : ActualMeasuredSubcut D) :
      ((P (row T).1).law).real (C∩p⁻¹'E.1)=μ.real (T.1∩E.1) :=
    congrArg ENNReal.toReal (hMark E T)
  let N0 (i : I) := if h : ∃ E : ActualMeasuredSubcut D,P (row E).1∈N i then h.choose else E0
  refine ⟨N0,fun E ε hε => ?_⟩
  let E' : ActualMeasuredSubcut D := ⟨D\E.1,hD.diff E.2.1,sdiff_subset⟩
  let v (m : ActualNarrowRadonLaw S) := m.law.real (C∩p⁻¹'E.1)
  let u (m : ActualNarrowRadonLaw S) := m.law.real (C∩p⁻¹'E'.1)
  let z := P (row E).1
  have hc : MeasurableSet C := hSing.measurableSet_nullSet.compl
  have hv : ContinuousOn v F := event_read_dom_continuous L _ (hc.inter (p.continuous.measurable E.2.1))
  have hu : ContinuousOn u F := event_read_dom_continuous L _ (hc.inter (p.continuous.measurable E'.2.1))
  have hNearV := Metric.continuousWithinAt_iff'.mp (hv z (hDom E)) (ε/2) (by positivity)
  have hNearU := Metric.continuousWithinAt_iff'.mp (hu z (hDom E)) (ε/2) (by positivity)
  have eNear := hNearV.and hNearU
  rw [eventually_nhdsWithin_iff] at eNear
  obtain ⟨O,hO,oO,hOz⟩ := mem_nhds_iff.mp eNear
  have hD' : z∈actualBoundary P := ⟨mem_range_self _,
    (liftRangeMidpointExtreme_iff_trace p.continuous.measurable hP hFull (row E).1).mpr (row E).2 |>.2⟩
  obtain ⟨i,hi,hOi⟩ := hN z hD' O oO hOz
  have hi' : ∃ T : ActualMeasuredSubcut D,P (row T).1∈N i := ⟨E,hi⟩
  have hiC : P (row (N0 i)).1∈N i := by
    dsimp only [N0]
    rw [dite_eq_left hi']
    exact hi'.choose_spec
  let T := N0 i
  obtain ⟨hV,hU⟩ := hO (hOi hiC) (hDom T)
  change dist ((P (row T).1).law.real (C∩p⁻¹'E.1))
    ((P (row E).1).law.real (C∩p⁻¹'E.1)) < ε/2 at hV
  change dist ((P (row T).1).law.real (C∩p⁻¹'E'.1))
    ((P (row E).1).law.real (C∩p⁻¹'E'.1)) < ε/2 at hU
  rw [hMarkR E T,hMarkR E E,inter_self,Real.dist_eq] at hV
  rw [hMarkR E' T,hMarkR E' E,show E.1∩E'.1=∅ by
    ext x; exact ⟨fun h => (h.2.2 h.1).elim,fun h => h.elim⟩,Real.dist_eq] at hU
  change |(μ (T.1∩E'.1)).toReal-(μ ∅).toReal|<ε/2 at hU
  rw [measure_empty,ENNReal.toReal_zero,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg] at hU
  have hT : T.1∩E'.1=T.1\E.1 := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,T.2.2 h.1,h.2⟩⟩
  have hE : μ.real E.1=μ.real (T.1∩E.1)+μ.real (E.1\T.1) := by
    have hg : Disjoint (T.1∩E.1) (E.1\T.1) :=
      disjoint_left.mpr fun _ h h' => h'.2 h.1
    have eq : (T.1∩E.1)∪(E.1\T.1)=E.1 := by
      ext x; by_cases h : x∈T.1 <;> simp [h]
    simp only [Measure.real]
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      ← measure_union hg (E.2.1.diff T.2.1),eq]
  rw [hE,abs_sub_comm,add_sub_cancel_left] at hV
  change |(μ (E.1\T.1)).toReal|<ε/2 at hV
  rw [abs_of_nonneg ENNReal.toReal_nonneg] at hV
  have hS : μ.real (E.1∆T.1)=μ.real (E.1\T.1)+μ.real (T.1\E.1) := by
    change (μ ((E.1\T.1)∪(T.1\E.1))).toReal=_
    rw [measure_union (disjoint_left.mpr fun _ h h' => h.2 h'.1) (T.2.1.diff E.2.1),
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    rfl
  exact ⟨i,by rw [hS,← hT]; exact (add_lt_add hV hU).trans_eq (by ring)⟩

#print axioms compact_boundary_network_subcut_density
end CutNetwork

end
end InvariantsAndUniversality.MeasureGeometry
