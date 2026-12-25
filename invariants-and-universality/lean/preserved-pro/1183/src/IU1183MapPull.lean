module
public import IU1183MapCuts
@[expose] public section
open MeasureTheory Set Function Filter Topology
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals RelativeDivisibility
set_option maxHeartbeats 1200000
universe u
variable {X : Type u} {Y J : Type*} [m : MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X}

/-- If every event comes from a coordinate modulo null sets then every
discrete-label representative with countable range also comes from that coordinate. -/
theorem labelFn_factor [Nonempty J] {p : X → Y}
    (h : ∀ A : Set X, MeasurableSet A → ∃ V : Set Y, MeasurableSet V ∧
      ∀ᵐ x ∂μ, p x ∈ V ↔ x ∈ A) (f : LabelFn X J) :
    ∃ g : LabelFn Y J, (g.val ∘ p) =ᵐ[μ] f.val := by
  classical
  let I := range f.val
  let : Countable I := f.countable.to_subtype
  choose V mV hV using fun i : I => h _ (f.fiber i.1)
  let A (i : I) := V i \ ⋃ j : {j : I // j ≠ i}, V j.1
  have mA (i : I) : MeasurableSet (A i) :=
    (mV i).diff (MeasurableSet.iUnion fun j => mV j.1)
  have dA : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hi.2 (mem_iUnion.mpr ⟨⟨j,hij.symm⟩,hj.1⟩)
  let r (i : I) : LabelFn Y J := ⟨fun _ => i.1, (countable_singleton i.1).mono
    (by rintro _ ⟨_,rfl⟩; rfl), fun _ => MeasurableSet.const _⟩
  obtain ⟨g,hg⟩ := labelFn_paste mA dA r
  refine ⟨g,?_⟩
  filter_upwards [ae_all_iff.mpr hV] with x hx
  let i : I := ⟨f.val x,mem_range_self x⟩
  apply hg i (p x)
  refine ⟨(hx i).mpr rfl,?_⟩
  intro ha
  obtain ⟨j,hj⟩ := mem_iUnion.mp ha
  exact j.2 (Subtype.ext (Eq.symm ((hx j.1).mp hj)))

/-- Full measurable charts give isometric pullback on counted label ranges. -/
theorem mapSpace_pull [IsFiniteMeasure μ] {ρ : Measure Y} [IsFiniteMeasure ρ]
    {p : X → Y} (hp : Measurable p) (law : μ.map p = ρ)
    (h : ∀ A : Set X, MeasurableSet A → ∃ V : Set Y, MeasurableSet V ∧
      ∀ᵐ x ∂μ, p x ∈ V ↔ x ∈ A) (J : Type*) [Nonempty J] :
    Nonempty (MapSpace ρ J ≃ᵢ MapSpace μ J) := by
  classical
  let L (g : LabelFn Y J) : LabelFn X J :=
    ⟨g.val ∘ p,g.countable.mono (range_comp_subset_range _ _),fun j => hp (g.fiber j)⟩
  have dd (f g : LabelFn Y J) :
      dist (mkLabel μ (L f)) (mkLabel μ (L g)) = dist (mkLabel ρ f) (mkLabel ρ g) := by
    rw [dist_mkLabel,dist_mkLabel]
    change (μ (p ⁻¹' {y | f.val y ≠ g.val y})).toReal = (ρ {y | f.val y ≠ g.val y}).toReal
    rw [← Measure.map_apply hp (f.meas_ne g),law]
  let r (z : MapSpace ρ J) := (mkLabel_surj ρ J z).choose
  have hr (z : MapSpace ρ J) : mkLabel ρ (r z) = z := (mkLabel_surj ρ J z).choose_spec
  let S (z : MapSpace ρ J) := mkLabel μ (L (r z))
  have di : Isometry S := by
    apply Isometry.of_dist_eq
    intro z w
    exact (dd _ _).trans (congrArg₂ dist (hr z) (hr w))
  have surj : Surjective S := by
    intro z
    obtain ⟨f,rfl⟩ := mkLabel_surj μ J z
    obtain ⟨g,hg⟩ := labelFn_factor h f
    refine ⟨mkLabel ρ g,Eq.trans ?_ (show mkLabel μ (L g) = mkLabel μ f from Quotient.sound hg)⟩
    apply dist_eq_zero.mp
    rw [show S (mkLabel ρ g) = mkLabel μ (L (r (mkLabel ρ g))) from rfl, dd,hr,dist_self]
  exact ⟨⟨Equiv.ofBijective S ⟨di.injective,surj⟩,di⟩⟩

/-- Replicas over one base have the same complete chart law, so their label
spaces are isometric. No transport by a pointwise inverse is required. -/
theorem mapSpace_same_chart [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ : Cardinal.{u}} (hm : RelativelyHomogeneous μ ⊥ univ κ)
    (hn : RelativelyHomogeneous ν ⊥ univ κ)
    (obs : observable ν (bot_le : ⊥ ≤ m) univ = observable μ (bot_le : ⊥ ≤ m) univ) (J : Type*) [Nonempty J] :
    Nonempty (MapSpace ν J ≃ᵢ MapSpace μ J) := by
  let s := RelativeFibreShape.ofCardinal κ
  obtain ⟨C⟩ := canonical_homogeneous_fibre_chart_recovered μ ⊥ bot_le κ hm
  obtain ⟨D⟩ := canonical_homogeneous_fibre_chart_recovered ν ⊥ bot_le κ hn
  let : IsProbabilityMeasure C.law := C.probability
  let : IsProbabilityMeasure D.law := D.probability
  have law : D.law = C.law := s.fair_unique_recovered _ _ D.fair C.fair
  have prod := D.product
  rw [law,obs] at prod
  have hv := viewMap_measurable (large := m) (small := ⊥) bot_le
  obtain ⟨e⟩ := mapSpace_pull (hv.prodMk C.measurable) C.product C.complete J
  obtain ⟨f⟩ := mapSpace_pull (hv.prodMk D.measurable) prod D.complete J
  exact ⟨f.symm.trans e⟩

#print axioms labelFn_factor
#print axioms mapSpace_pull
#print axioms mapSpace_same_chart
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
