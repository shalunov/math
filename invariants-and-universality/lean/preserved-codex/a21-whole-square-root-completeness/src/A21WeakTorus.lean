import IUSmoothTopology
import A21WeakPrinted

open Set Filter MeasureTheory Function A21Weak
open scoped ENNReal Topology
noncomputable section
namespace ToralAbC

theorem volumeC_null_singletons : NullSingletonClass (volume : Measure C) := by
  let J := AddCircle.measurableEquivIoc (1 : ℝ) 0
  have hj : MeasurePreserving J (volume : Measure C) ((volume : Measure ℝ).comap Subtype.val) :=
    AddCircle.measurePreserving_equivIoc 1
  constructor
  intro x
  have hh := hj.measure_preimage (measurableSet_singleton (J x)).nullMeasurableSet
  have hz : J ⁻¹' {J x} = {x} := by ext y; simp [J.injective.eq_iff]
  rw [hz] at hh
  rw [hh]
  have ha : MeasurableEmbedding (Subtype.val : Set.Ioc (0 : ℝ) (0 + 1) → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioc
  rw [Measure.comap_apply _ ha.injective (fun _ hs => ha.measurableSet_image.mpr hs)
    _ (measurableSet_singleton (J x))]
  simp

theorem area_null_singletons : NullSingletonClass area := by
  let : NullSingletonClass (volume : Measure C) := volumeC_null_singletons
  simpa only [area] using (inferInstance : NullSingletonClass ((volume : Measure C).prod volume))

def projectionHom : V →+ Torus where
  toFun := πT
  map_zero' := by simp [πT]
  map_add' x y := by
    exact Prod.ext
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_add x.1 y.1)
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).map_add x.2 y.2)

theorem torus_projection_uniform : UniformContinuous πT :=
  uniformContinuous_of_continuousAt_zero projectionHom quotientT.continuous.continuousAt

theorem eventually_both_of_continuous {Z : Type*} [TopologicalSpace Z]
    {R : Z → Lift} (hc : Continuous R) (z : Z) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ t in 𝓝 z, Both 0 r (R t) (R z) := by
  let U : Set Lift := {g | ∃ s < r, Both 0 s (R z) g}
  have hU : IsOpen U := by
    change ∀ g ∈ U, ∃ k s, 0 < s ∧ ∀ w, Both k s g w → w ∈ U
    rintro g ⟨s,hs,hgs⟩
    refine ⟨0,(r-s)/2,by linarith,fun w hgw => ?_⟩
    exact ⟨s+(r-s)/2,by linarith,hgs.trans hgw⟩
  have hz : R z ∈ U := by
    refine ⟨0,hr,?_⟩
    exact ⟨fun x => by simp,fun x => by simp⟩
  filter_upwards [(hU.preimage hc).mem_nhds hz] with t ht
  obtain ⟨s,hs,h⟩ := ht
  exact h.symm.mono le_rfl hs.le

theorem uniform_forward_reverse_of_lift {Z : Type*} [TopologicalSpace Z]
    {R : Z → Lift} (hc : Continuous R) (z : Z) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ t in 𝓝 z, ∀ x, dist ((R t).torus x) ((R z).torus x) ≤ r ∧
      dist ((R t).torus.symm x) ((R z).torus.symm x) ≤ r := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp torus_projection_uniform r hr
  filter_upwards [eventually_both_of_continuous hc z (δ / 2) (half_pos hδ)] with t ht x
  obtain ⟨y,rfl⟩ := quotientT.surjective x
  have hup := (ht.1.val y).trans_lt (half_lt_self hδ)
  have hrev := (ht.2.val y).trans_lt (half_lt_self hδ)
  change dist (down (R t).up (πT y)) (down (R z).up (πT y)) ≤ r ∧
    dist (down (R t).rev (πT y)) (down (R z).rev (πT y)) ≤ r
  rw [(R t).deck.covers,(R z).deck.covers,(R t).rdeck.covers,(R z).rdeck.covers]
  exact ⟨(h hup).le,(h hrev).le⟩

theorem continuous_lift_tower_lebesgue {Z : Type*} [TopologicalSpace Z]
    {R : Z → Lift} (hc : Continuous R) :
    ∃ e q, ∃ (he : MeasurePreserving e (law area) intervalVol)
      (hq : MeasurePreserving q intervalVol (law area))
      (heq : LeftInverse e q) (hqe : (fun x => q (e x)) =ᵐ[law area] id),
      @Continuous Z (AeAut intervalVol) inferInstance (weakTopology intervalVol)
        (fun z => Quotient.mk _ ((tagAuto area printedTag (printedFibres (R z).torus.toEquiv)
          (printed_fibres_preserving (R z).law (R z).rlaw)
          (printed_fibres_symm_preserving (R z).law (R z).rlaw)).transported e q he hq heq hqe)) := by
  let : NullSingletonClass area := area_null_singletons
  exact printed_tower_weak_to_lebesgue area (fun z => (R z).torus.toEquiv)
    (fun z => (R z).law) (fun z => (R z).rlaw)
    (fun z r hr => (uniform_forward_reverse_of_lift hc z r hr).mono (fun _ ht x => (ht x).1))
    (fun z r hr => (uniform_forward_reverse_of_lift hc z r hr).mono (fun _ ht x => (ht x).2))

end ToralAbC

