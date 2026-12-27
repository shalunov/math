import Classes
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Algebra.SeparationQuotient.Basic

/-! The positive group clauses of the fixed-cardinal corollary. -/

namespace FixedCardinal

open Topology Filter Cardinal
open InvariantsUniversality.FamilyLeftCompletion InvariantsUniversality.ModelHistory
open scoped Topology Cardinal

universe u

/-- Birkhoff–Kakutani in the form needed by the universal metric host.
Use dyadic left-invariant gauges for a countable local base, then combine
their distances with the countable product metric. -/
theorem birkhoff_kakutani (G : Type u) [Group G] [t : TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TopologicalSpace.MetrizableSpace G] :
    ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ a x y : G, @dist G m.toDist (a*x) (a*y) = @dist G m.toDist x y := by
  obtain ⟨V, hb⟩ := (𝓝 (1 : G)).exists_antitone_basis
  obtain ⟨Q, hl, _, hi⟩ :=
    exists_generating_leftGauges V hb.mem (fun _ => hb.mem_iff.mp)
  let f (x : G) (i : ℕ) := gaugeCoordinate Q i x
  let m : MetricSpace (∀ i, GaugeCompletion Q i) := PiCountable.metricSpace
  refine ⟨MetricSpace.induced f hi.injective m, hi.eq_induced.symm, ?_⟩
  intro a x y
  change dist (f (a*x)) (f (a*y)) = dist (f x) (f y)
  simp only [PiCountable.dist_eq_tsum, f, gaugeCoordinate_dist, hl]

/-- A single host in the specified variety, chosen before the metrizable
guests. The constructed left-invariant metric on each guest induces
its original topology. -/
theorem metric_universal (T : Set GroupIdentity) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) : Universal (metricClass κ T) := by
  obtain ⟨H, gH, mH, htop, _, hw, ht, hu⟩ := metricUniversal_in_identities T hκ hpow
  let host : TGroup := { X := H }
  refine ⟨host, ⟨hw, ?_, ht⟩, ?_⟩
  · exact (inferInstance : TopologicalSpace.MetrizableSpace H)
  · rintro G ⟨hG, hm, hT⟩
    obtain ⟨m, heq, hl⟩ := birkhoff_kakutani G.X
    let _ : MetricSpace G.X := m.replaceTopology heq.symm
    obtain ⟨f, hf⟩ := hu G.X hl hG hT
    exact ⟨f, hf.isEmbedding⟩

private theorem weight_character {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}}
    (h : WeightBound X κ) : CharacterBound X κ := by
  obtain ⟨S, hc, hb⟩ := h
  intro x
  let B := {U ∈ S | x ∈ U}
  refine ⟨B, (Cardinal.mk_le_mk_of_subset (show B ⊆ S from fun _ hu => hu.1)).trans hc,
    Filter.hasBasis_iff.mpr ?_⟩
  intro W
  rw [hb.mem_nhds_iff]
  constructor
  · rintro ⟨U, hU, hx, hw⟩
    exact ⟨⟨U,hU,hx⟩,trivial,hw⟩
  · rintro ⟨⟨U,hU,hx⟩,_,hw⟩
    exact ⟨U,hU,hx,hw⟩

/-- An invariant pseudometric on an abelian group makes the operations
continuous even if it fails to distinguish points. -/
private theorem gauge_topological (X : Type u) [CommGroup X] [PseudoMetricSpace X]
    (hl : ∀ a x y : X, dist (a*x) (a*y) = dist x y) : IsTopologicalGroup X := by
  have hr (a x y : X) : dist (x*a) (y*a) = dist x y := by
    rw [mul_comm x a, mul_comm y a, hl]
  have hi (x y : X) : dist x⁻¹ y⁻¹ = dist x y := by
    rw [← hl x, mul_inv_cancel, ← hr y, one_mul, mul_assoc, inv_mul_cancel,
      mul_one, dist_comm]
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply Metric.continuous_iff.mpr
    intro b ε hε
    refine ⟨ε / 2, half_pos hε, fun a ha => ?_⟩
    rw [Prod.dist_eq] at ha
    refine (dist_triangle _ (a.1 * b.2) _).trans_lt ?_
    rw [hl, hr]
    exact (add_lt_add (max_lt_iff.mp ha).2 (max_lt_iff.mp ha).1).trans_eq (add_halves ε)
  · exact (Isometry.of_dist_eq (f := fun x : X => x⁻¹) hi).continuous

/-- A single gauge factors through its metric quotient. The inclusion
into the completion recovers the original coordinate exactly. -/
private theorem gauge_factor (X : Type u) [CommGroup X] [PseudoMetricSpace X]
    (hl : ∀ a x y : X, dist (a*x) (a*y) = dist x y)
    {Y : Type u} [MetricSpace Y] (o : X → Y) (ho : Isometry o) :
    ∃ (H : TGroup.{u}) (f : X →* H.X) (e : H.X → Y),
      H.Abelian ∧ TopologicalSpace.MetrizableSpace H.X ∧
      Function.Surjective f ∧ IsEmbedding e ∧ e ∘ f = o := by
  let _ : IsTopologicalGroup X := gauge_topological X hl
  let H : TGroup := { X := SeparationQuotient X }
  let f : X →* SeparationQuotient X := SeparationQuotient.mkMonoidHom
  have he (x y : X) (h : Inseparable x y) : o x = o y :=
    dist_eq_zero.mp ((ho.dist_eq x y).trans (Metric.inseparable_iff.mp h))
  let e := SeparationQuotient.lift o he
  have hsur : Function.Surjective f := SeparationQuotient.surjective_mk
  have hiso : Isometry e := by
    apply Isometry.of_dist_eq
    intro a b
    obtain ⟨x,rfl⟩ := hsur a
    obtain ⟨y,rfl⟩ := hsur b
    exact (ho.dist_eq x y).trans (SeparationQuotient.dist_mk x y).symm
  exact ⟨H, f, e, fun x y => mul_comm (G := SeparationQuotient X) x y,
    (inferInstance : TopologicalSpace.MetrizableSpace (SeparationQuotient X)),
    hsur, hiso.isEmbedding, rfl⟩

/-- Use exactly κ indices, allowing repeated or trivial coordinates. Each
quotient has a small dense set, namely the image of the same dense subgroup.
The product map induces the original topology because the gauge coordinates
factor through it by embeddings. -/
theorem abelian_factors_indexed {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (G : TGroup.{u})
    (hG : abelianClass κ G) :
    ∃ H : κ.ord.ToType → TGroup.{u}, (∀ i, metricAbelianClass κ (H i)) ∧
      ∃ f : G.X →* (∀ i, (H i).X), IsEmbedding f := by
  let _ : CommGroup G.X := { G.group with mul_comm := hG.2 }
  obtain ⟨Q, hl, _, hi⟩ := characterBound_leftGauges (weight_character hG.1)
  have hs (i : κ.ord.ToType) :
      ∃ (H : TGroup.{u}) (f : G.X →* H.X) (e : H.X → GaugeCompletion Q i),
        H.Abelian ∧ TopologicalSpace.MetrizableSpace H.X ∧
        Function.Surjective f ∧ IsEmbedding e ∧ e ∘ f = gaugeCoordinate Q i := by
    let _ : PseudoMetricSpace G.X := inferInstanceAs (PseudoMetricSpace (GaugeSpace Q i))
    exact gauge_factor G.X (hl i) (gaugeCoordinate Q i)
      (Isometry.of_dist_eq (gaugeCoordinate_dist Q i))
  choose H f e ha hm hsur he hcomp using hs
  have hj : IsInducing (MonoidHom.pi f) := by
    apply (IsInducing.piMap (fun i => (he i).isInducing)).of_comp_iff.mp
    have eq : Pi.map e ∘ MonoidHom.pi f = fun x i => gaugeCoordinate Q i x := by
      funext x i
      exact congrFun (hcomp i) x
    rw [eq]
    exact hi
  refine ⟨H, ?_, MonoidHom.pi f, hj, hj.injective⟩
  obtain ⟨D, hd, hc⟩ := weightBound_small_denseSubgroup hκ hG.1
  intro i
  refine ⟨?_, hm i, ha i⟩
  have hcont : Continuous (f i) := (continuous_apply i).comp hj.continuous
  have hden : DenseRange ((f i) ∘ (Subtype.val : D → G.X)) :=
    (hsur i).denseRange.comp hd.denseRange_val hcont
  let _ : TopologicalSpace.MetrizableSpace (H i).X := hm i
  let _ : MetricSpace (H i).X := TopologicalSpace.metrizableSpaceMetric _
  exact rationalBox_weight (oneMetricGauge_inducing.{u,u} _) hden hκ le_rfl
    (Cardinal.mk_le_aleph0.trans hκ) hc

theorem abelian_factors {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (G : TGroup.{u})
    (hG : abelianClass κ G) :
    ∃ (I : Type u) (H : I → TGroup.{u}), #I ≤ κ ∧ (∀ i, metricAbelianClass κ (H i)) ∧
      ∃ f : G.X →* (∀ i, (H i).X), IsEmbedding f := by
  obtain ⟨H, hH, hf⟩ := abelian_factors_indexed hκ G hG
  exact ⟨_, H, (mk_ord_toType κ).le, hH, hf⟩

/-- A fixed power of the metrizable abelian host receives arbitrary
Hausdorff abelian topological groups of the prescribed weight. -/
theorem abelian_universal {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) : Universal (abelianClass κ) := by
  obtain ⟨H, hH, hu⟩ := metric_universal abelianLaw hκ hpow
  let K : TGroup := { X := κ.ord.ToType → H.X }
  refine ⟨K, ⟨?_, ?_⟩, ?_⟩
  · exact weightBound_pi (X := fun _ : κ.ord.ToType => H.X) hκ.le
      (mk_ord_toType κ).le (fun _ => hH.1)
  · exact fun x y => funext fun i => (abelianLaw_iff H.X).mp hH.2.2 (x i) (y i)
  · intro G hG
    obtain ⟨Y, hY, f, hf⟩ := abelian_factors_indexed hκ.le G hG
    have h (i : κ.ord.ToType) : ∃ e : (Y i).X →* H.X, IsEmbedding e :=
      hu (Y i) ⟨(hY i).1, (hY i).2.1, (abelianLaw_iff _).mpr (hY i).2.2⟩
    choose e he using h
    let c (i : κ.ord.ToType) := (e i).comp ((Pi.evalMonoidHom (fun j => (Y j).X) i).comp f)
    exact ⟨MonoidHom.pi c, (IsEmbedding.piMap (f := fun i => e i) he).comp hf⟩

end FixedCardinal
