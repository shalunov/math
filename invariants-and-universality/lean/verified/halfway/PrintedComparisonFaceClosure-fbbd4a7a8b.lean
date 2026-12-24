module
public import PrintedComparisonFiniteConvexFaceFull
public import PhysicalFactorDensity
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {W Y J : Type*} [MeasurableSpace W] [MeasurableSpace Y]
variable {H : J→Measure W} {q : W→Y} {μ : Measure Y}

theorem finite_map_univ {a : Measure W} (mq : Measurable q)
    (h : a.map q=μ) : a univ=μ univ := by
  have e := congrArg (fun m : Measure Y=>m univ) h
  rwa [Measure.map_apply mq MeasurableSet.univ,preimage_univ] at e

theorem face_dominated_approximations {I : Type*}
    (T : I→Measure W) [∀ i,IsFiniteMeasure (T i)] (mq : Measurable q)
    (K : Set (Measure W)) (f : finiteConvexFace (actualLiftSet H q μ) K)
    (hT : ∀ i,T i∈K) {γ₀ : Measure W} (h₀ : γ₀∈K)
    (ρ : Measure W) [IsFiniteMeasure ρ] (hm : ρ.map q=μ) (hρ : CountablyGeneratedAC T ρ)
    {ε : ℝ} (he : 0<ε) :
    ∃ z∈K, overlapDistance ρ z<ε := by
  obtain ⟨v,γ,c,hγ,hc,hv,hvc,hn⟩ := face_generated_subfragment T K f hT h₀ ρ hρ he
  let _ : IsFiniteMeasure v := isFiniteMeasure_of_le ρ hv
  have g := f.1 hγ
  let _ := g.1
  let β := v.map q
  let _ : IsFiniteMeasure μ := hm ▸ inferInstanceAs (IsFiniteMeasure (ρ.map q))
  have b : β≤μ := (Measure.map_mono hv mq).trans_eq hm
  let α := μ-β
  have a : α≤μ := Measure.sub_le
  have ha : α+β=μ := Measure.sub_add_cancel_of_le b
  let _ : IsFiniteMeasure α := isFiniteMeasure_of_le μ a
  let ξ := physicalFactorLift q γ α
  have aac : α≪γ.map q := a.absolutelyContinuous.trans (g.2.2 ▸ .rfl)
  let _ : IsFiniteMeasure ξ := physicalFactorLift_finite mq γ α aac
  have hξ : ξ ≤ γ := by
    have e := physicalFactorLift_add mq γ α β
    rw [ha,← g.2.2,physicalFactorLift_same_ref mq γ] at e
    exact (Measure.le_add_right (le_refl ξ)).trans_eq e.symm
  let z := v+ξ
  have hzmap : z.map q=μ := by
    unfold z ξ
    rw [Measure.map_add _ _ mq,physicalFactorLift_readback mq γ α aac,add_comm]
    exact ha
  have hzle : z≤(c+1)•γ := by
    rw [add_smul,one_smul]
    exact add_le_add hvc hξ
  have hzin : z∈K := finiteConvexFace_absorbs_dominated mq K f hγ
    ⟨inferInstanceAs (IsFiniteMeasure (v+ξ)),g.2.1.trans_ac (Measure.absolutelyContinuous_of_le_smul hzle),hzmap⟩
    _ (ENNReal.add_ne_top.2 ⟨hc,by simp⟩) hzle
  have hvl : v≤ρ⊓z := le_inf hv (Measure.le_add_right le_rfl)
  have l : (v univ).toReal≤((ρ⊓z) univ).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top ρ _) ((inf_le_left : ρ⊓z≤ρ) _)) (hvl _)
  exact ⟨z,hzin,(sub_le_sub_left l _).trans_lt hn⟩

theorem finite_measure_real_residual {a v : Measure W} [IsFiniteMeasure a] [IsFiniteMeasure v]
    (h : v≤a) (E : Set W) :
    (a E).toReal=(v E).toReal+((a-v) E).toReal := by
  have e : v+(a-v)=a := (add_comm _ _).trans (Measure.sub_add_cancel_of_le h)
  have e' := congrArg (fun v : Measure W=>v E) e
  rw [Measure.add_apply] at e'
  rw [← e',ENNReal.toReal_add (measure_ne_top v E)
    (ne_top_of_le_ne_top (measure_ne_top a E) ((Measure.sub_le : a-v≤a) E))]

theorem overlapDistance_controls_event {a b : Measure W} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (h : a univ=b univ) (E : Set W) :
    |(a E).toReal-(b E).toReal|≤overlapDistance a b := by
  let v := a⊓b
  let _ : IsFiniteMeasure v := isFiniteMeasure_of_le a inf_le_left
  have va : v≤a := inf_le_left
  have vb : v≤b := inf_le_right
  have e := finite_measure_real_residual va E
  have e' := finite_measure_real_residual vb E
  have ea := finite_measure_real_residual va univ
  have eb := finite_measure_real_residual vb univ
  rw [h] at ea
  have ma : ((a-v) E).toReal≤((a-v) univ).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top a univ) ((Measure.sub_le : a-v≤a) _))
      (measure_mono (subset_univ _))
  have mb : ((b-v) E).toReal≤((b-v) univ).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top b univ) ((Measure.sub_le : b-v≤b) _))
      (measure_mono (subset_univ _))
  unfold overlapDistance
  change _ ≤ (a univ).toReal-(v univ).toReal
  rw [abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := (a-v) E),ENNReal.toReal_nonneg (a := (b-v) E),
    congrArg ENNReal.toReal h]

theorem overlapDistance_common_small_implies_equal {a b : Measure W}
    [IsFiniteMeasure a] [IsFiniteMeasure b] (h : a univ=b univ)
    (near : ∀ ε : ℝ,0<ε→∃ z : Measure W, IsFiniteMeasure z ∧ z univ=a univ ∧
      overlapDistance a z<ε ∧ overlapDistance b z<ε) : a=b := by
  apply Measure.ext
  intro E _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top a _) (measure_ne_top b _)).1
  by_contra hne
  have hδ : 0 < |(a E).toReal-(b E).toReal| / 2 := by
    apply half_pos
    exact abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨z,hz,hm,ha,hb⟩ := near _ hδ
  let _ := hz
  have h1 := (overlapDistance_controls_event hm.symm E).trans_lt ha
  have h2 := (overlapDistance_controls_event (h.symm.trans hm.symm) E).trans_lt hb
  have ht := abs_sub_le ((a E).toReal) ((z E).toReal) ((b E).toReal)
  rw [abs_sub_comm ((z E).toReal) ((b E).toReal)] at ht
  linarith

#print axioms face_dominated_approximations
#print axioms overlapDistance_controls_event
#print axioms overlapDistance_common_small_implies_equal
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
