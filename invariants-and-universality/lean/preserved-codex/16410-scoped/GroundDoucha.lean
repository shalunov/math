import GroundBi
import SinPart

/-!
The instance of Doucha's metric conclusion used by §16.4.10.
A dense set of size at most κ gives at most κ points under κ^ℵ₀ = κ.
This lets the template construction represent each full guest on a subset
of κ instead of extending a map defined only on a dense subgroup.
-/

set_option autoImplicit false
set_option warningAsError true

universe u

namespace InvariantsUniversality.OmittedGroup.Metric
open IU.FixedGroupHosts
open FamilyLeftCompletion ModelHistory
open scoped Cardinal

private def RightInvariant {W : Type u} (j : GaugeTemplate W OneGaugeIndex.{u}) : Prop :=
  letI := j.group
  ∀ i a x y, j.gauge.d i (x * a) (y * a) = j.gauge.d i x y

private theorem represent {W X : Type u} [Group X] [MetricSpace X] [IsTopologicalGroup X]
    (hX : BiInvariant X) (hc : #X ≤ #W) :
    ∃ j : GaugeTemplate W OneGaugeIndex.{u}, letI := j.group
      RightInvariant j ∧ ∃ p : X →* j.carrier,
        ∀ i x y, j.gauge.d i (p x) (p y) = dist x y := by
  let Q : GaugeFamily X OneGaugeIndex.{u} := oneMetricGauge X
  have hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y := fun _ => hX.1
  have hD : #((⊤ : Subgroup X) : Set X) ≤ #W := (Cardinal.mk_set_le _).trans hc
  obtain ⟨j, p, hp, he⟩ := GaugeTemplate.exists_gaugedCode_surj Q hQl
    (oneMetricGauge_inducing.{u,u} X) ⊤ hD
  let := j.group
  refine ⟨j, ?_, p.comp Subgroup.topEquiv.symm.toMonoidHom, fun i x y => he i _ _⟩
  intro i a x y
  obtain ⟨a, rfl⟩ := hp a
  obtain ⟨x, rfl⟩ := hp x
  obtain ⟨y, rfl⟩ := hp y
  rw [← map_mul, ← map_mul, he, he]
  exact hX.2 _ _ _

/-- The weight lower bound follows from embedding a discrete abelian group. -/
private theorem weight_lower {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {H : Type u} [Group H] [MetricSpace H]
    (hu : ∀ (G : Type u) [Group G] [MetricSpace G] [IsTopologicalGroup G],
      BiInvariant G → (∃ D : Set G, Dense D ∧ #D ≤ κ) → ∃ f : G →* H, Isometry f)
    {μ : Cardinal.{u}} (hμ : WeightAtMost H μ) : κ ≤ μ := by
  classical
  let G := Multiplicative (κ.out →₀ ℤ)
  let : Infinite κ.out := Cardinal.aleph0_le_mk_iff.mp ((Cardinal.mk_out κ).symm ▸ hκ)
  have hcard : #G = κ := by
    change #(κ.out →₀ ℤ) = κ
    rw [Cardinal.mk_finsupp_lift_of_infinite, Cardinal.lift_uzero, Cardinal.mk_out,
      Cardinal.mk_int, Cardinal.lift_aleph0, max_eq_left hκ]
  let : MetricSpace G := unitDiscreteMetric G
  let : DiscreteTopology G := ⟨unitDiscreteMetric_topology G⟩
  let : IsTopologicalGroup G := isTopologicalGroup_of_discreteTopology
  have hB : BiInvariant G := by
    refine ⟨unitDiscreteMetric_left G, ?_⟩
    intro a x y
    rw [mul_comm x a, mul_comm y a]
    exact unitDiscreteMetric_left G a x y
  obtain ⟨f, hf⟩ := hu G hB ⟨Set.univ, dense_univ, (Cardinal.mk_set_le _).trans_eq hcard⟩
  obtain ⟨B, hB, hsize⟩ := hμ
  have hw : WeightBound G μ := weightBound_of_inducing hf.isEmbedding.isInducing ⟨B, hsize, hB⟩
  exact hcard ▸ card_le_weightBound_of_discrete hw

theorem douchaAt_of_power {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) (hseq : κ ^ ℵ₀ = κ) : DouchaAt κ := by
  let J := {j : GaugeTemplate κ.out OneGaugeIndex.{u} // RightInvariant j}
  let G (j : J) : Type u := j.val.carrier
  let (j : J) : Group (G j) := j.val.group
  have hG (j : J) : #(G j) ≤ κ := (Cardinal.mk_set_le _).trans_eq (Cardinal.mk_out κ)
  obtain ⟨H, gH, mH, hT, hcard, hL, hR, hu⟩ :=
    Bi.metric_templates (J := J) (G := G) (fun j => j.val.gauge)
      (fun j => j.val.left) (fun j => j.property) hκ hpow hG
  let := gH
  let := mH
  have hUniv (X : Type u) [Group X] [MetricSpace X] [IsTopologicalGroup X]
      (hX : BiInvariant X) (hd : ∃ D : Set X, Dense D ∧ #D ≤ κ) :
      ∃ f : X →* H, Isometry f := by
    obtain ⟨D, hd, hD⟩ := hd
    obtain ⟨B, hsize, hB⟩ := rationalBox_weight (oneMetricGauge_inducing.{u,u} X)
      hd.denseRange_val le_rfl hκ.le Cardinal.mk_le_aleph0 hD
    have hc : #X ≤ #κ.out := (metrizable_card_of_small_basis (X := X) ⟨B, hB, hsize⟩).trans_eq
      (hseq.trans (Cardinal.mk_out κ).symm)
    obtain ⟨j, hr, p, hp⟩ := represent hX hc
    let i : J := ⟨j, hr⟩
    obtain ⟨f, hf⟩ := hu i
    exact ⟨f.comp p, Isometry.of_dist_eq fun x y => (hf (p x) (p y)).trans (hp PUnit.unit x y)⟩
  obtain ⟨B, hsize, hB⟩ := rationalBox_weight (oneMetricGauge_inducing.{u,u} H)
    denseRange_id le_rfl hκ.le Cardinal.mk_le_aleph0 hcard
  exact ⟨H, gH, mH, hT, ⟨hL,hR⟩, ⟨⟨B, hB, hsize⟩, fun μ hμ hm =>
    hμ.not_ge (weight_lower hκ.le hUniv hm)⟩, hUniv⟩

end InvariantsUniversality.OmittedGroup.Metric

#print axioms InvariantsUniversality.OmittedGroup.Metric.douchaAt_of_power
