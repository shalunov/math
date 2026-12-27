import PositiveGroups

/-! A single metric gauge template yields its own host at the same
weight bound. The construction uses only the size of the dense code. -/

namespace FixedCardinal

open Topology UniformSpace Cardinal
open InvariantsUniversality.FamilyLeftCompletion InvariantsUniversality.ModelHistory

universe u

/-- Complete the left uniformity of the template and take the units.
The same metrizable group, satisfying all the given identities, receives
every group whose dense subgroup has this metric presentation. -/
theorem template_host {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (T : Set GroupIdentity)
    (B : GaugeTemplate κ.ord.ToType OneGaugeIndex.{u})
    (hLaw : @SatisfiesGroupIdentities B.carrier B.group T) :
    ∃ H : TGroup.{u}, metricClass κ T H ∧
      ∀ (X : Type u) [Group X] [MetricSpace X] [IsTopologicalGroup X],
        (∀ a x y : X, dist (a*x) (a*y) = dist x y) →
        ∀ (D : Subgroup X), Dense (D : Set X) →
        ∀ (c : @MonoidHom D B.carrier (by infer_instance) B.group.toMulOneClass.toMulOne),
        (∀ i x y, B.gauge.d i (c x) (c y) = dist x.val y.val) →
        ∃ f : X →* H.X, Topology.IsEmbedding f := by
  let A := ↥B.carrier
  let _ : Group A := B.group
  let P := B.gauge
  let _ : UniformSpace A := gaugeUniformSpace P
  have hA : #A ≤ κ := (Cardinal.mk_subtype_le _).trans_eq (mk_ord_toType κ)
  have hm : ∀ a ∈ (Set.univ : Set A), FiniteConjugateModulus P a :=
    fun a _ => B.conjugacy a
  have h := toJoint (gaugeJoint_of_gaugeUniform P)
  have hL := gaugeLeftStable B.left
  have hR := uniformContinuous_right_of_generators (gaugeJoint_of_gaugeUniform P)
    B.left Set.univ Submonoid.closure_univ hm
  let _ := completedMonoid h hL hR
  let U := (Completion A)ˣ
  have hHost := character_completion_host P B.left Set.univ Submonoid.closure_univ hm
    (ν := ℵ₀) le_rfl hκ Cardinal.mk_le_aleph0 hA
  have hLawU : SatisfiesGroupIdentities U T :=
    fun w hw => units_preserve_identities h hL hR (hLaw w hw)
  obtain ⟨m, htop, hdist, _⟩ :=
    unitMetric_of_singleObserver P B.left Set.univ Submonoid.closure_univ hm
  let _ : MetricSpace U := m.replaceTopology htop.symm
  have : IsTopologicalGroup U := hHost.1
  let H : TGroup.{u} := { X := U }
  refine ⟨H, ⟨hHost.2.2, (inferInstance : TopologicalSpace.MetrizableSpace U), hLawU⟩, ?_⟩
  intro X _ _ _ hl D hd c he
  let Q : GaugeFamily X OneGaugeIndex.{u} := oneMetricGauge X
  have hQc : ∀ i, Continuous (fun p : X × X => Q.d i p.1 p.2) :=
    fun _ => continuous_fst.dist continuous_snd
  have hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y := fun _ => hl
  have hFit (i : OneGaugeIndex.{u}) (x y : D) :
      dist (gaugeCoordinate P i (c x)) (gaugeCoordinate P i (c y)) = Q.d i x.val y.val :=
    (gaugeCoordinate_dist P i _ _).trans (he i x y)
  let _ : UniformSpace X := IsTopologicalGroup.leftUniformSpace X
  have : IsLeftUniformGroup X := ⟨rfl⟩
  obtain ⟨f, _, hf, _⟩ := exists_guest_extension h hL hR D hd c Q hQc hQl hFit
  have hi : Isometry (f : X → U) := Isometry.of_dist_eq fun x y =>
    (hdist (f x) (f y)).trans (hf PUnit.unit x y)
  exact ⟨f, hi.isEmbedding⟩

end FixedCardinal
