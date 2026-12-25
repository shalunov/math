module
public import IU1183StrongZ
public import IU1183ExtensorLift
public import IU1183ModelDensity
public import IU1183Contractible
public import IU1183SmallHomotopy
@[expose] public section
open Set Function Filter Topology TopologicalSpace
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u
set_option maxHeartbeats 1200000

abbrev BoundaryHilbert (Y : Type u) [TopologicalSpace Y] :=
  ℓ²((metricDensity Y).ord.ToType, ℝ)

/-- First construction in the proof of Toruńczyk 2.3, after the correction.
The infinity slice is identified with the product of the two spaces. -/
def ProjectionApproximation (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ U : Set (Set Y), (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
    ∃ g : Y × BoundaryHilbert Y → Y, IsClosedEmbedding g ∧ StrongZ (range g) ∧
      ∃ H : (Y × BoundaryHilbert Y) × unitInterval → Y, Continuous H ∧
        (∀ p, H (p,0) = p.1) ∧ (∀ p, H (p,1) = g p) ∧
        ∀ p, ∃ V ∈ U, ∀ t, H (p,t) ∈ V

theorem projection_approximation {Y : Type u} [TopologicalSpace Y]
    (h : HilbertCriteria.{u} Y) (hi : ℵ₀ ≤ metricDensity Y) : ProjectionApproximation Y := by
  let : IsCompletelyMetrizableSpace Y := h.2.1
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨hu,hr,hs⟩ := HilbertCriteria.domains.{u,u} h
  have appr := strong_approximation hu hr hs
  intro U ho hc
  obtain ⟨L,hL,h0,h1,R,hR,hm⟩ := small_homotopy hs U ho hc
  have hd : Cardinal.lift.{u} (metricDensity (Y × BoundaryHilbert Y)) ≤
      Cardinal.lift.{u} (metricDensity Y) := Cardinal.lift_le.mpr (model_product_density Y hi)
  obtain ⟨g,hg,hgR,hz⟩ := appr _ hd Prod.fst continuous_fst R hR
  refine ⟨g,hg,hz,fun p => L ((p.1.1,g p.1),p.2),?_,fun p => h0 _ _,fun p => h1 _ _,
    fun p => hm _ (hgR p)⟩
  exact hL.comp ((continuous_fst.fst.prodMk (hg.continuous.comp continuous_fst)).prodMk
    continuous_snd)

/-- Verified hypotheses and projection approximation, with no classification
principle in the definition. The test universe is independent of the target. -/
def RecognitionData (Y : Type u) [TopologicalSpace Y] : Prop :=
  HilbertCriteria.{max w u} Y ∧ ContractibleSpace Y ∧ ConnectedSpace Y ∧
    ℵ₀ ≤ metricDensity Y ∧ StrongApproximation.{w,u} Y ∧ ProjectionApproximation Y ∧
    metricDensity (BoundaryHilbert Y) = metricDensity Y

theorem HilbertCriteria.recognition {Y : Type u} [TopologicalSpace Y]
    (h : HilbertCriteria.{max w u} Y) (hi : ℵ₀ ≤ metricDensity Y) :
    RecognitionData.{w} Y := by
  let : Nonempty Y := h.1
  let : IsCompletelyMetrizableSpace Y := h.2.1
  obtain ⟨hu,hr,hs⟩ := HilbertCriteria.domains.{w,u} h
  have hy : HilbertCriteria.{u} Y := ⟨h.1,h.2.1,h.2.2.1,hs,h.2.2.2.2⟩
  refine ⟨h,hs.contractible,hs.connected,hi,strong_approximation hu hr hs,
    projection_approximation hy hi,?_⟩
  have eq := Cardinal.mk_ord_toType (metricDensity Y)
  let : Infinite (metricDensity Y).ord.ToType := Cardinal.infinite_iff.mpr (hi.trans_eq eq.symm)
  exact (l2_density _).trans eq

#print axioms projection_approximation
#print axioms HilbertCriteria.recognition
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
