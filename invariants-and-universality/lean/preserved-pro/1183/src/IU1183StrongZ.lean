module
public import IU1183PowerEmbedding
public import IU1183Universal
public import IU1183Weight
@[expose] public section
open Set Function Filter Topology TopologicalSpace
open scoped Cardinal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1200000

/-- The closure condition of Toruńczyk's 1985 correction, §A and §C.
The relations used here include the union of the squares of any open cover. -/
def StrongZ {Y : Type v} [TopologicalSpace Y] (K : Set Y) : Prop :=
  IsClosed K ∧ ∀ R : Set (Y × Y), (∀ y, R ∈ 𝓝 (y,y)) →
    ∃ h : Y → Y, Continuous h ∧ (∀ y, (y,h y) ∈ R) ∧ Disjoint (closure (range h)) K

/-- The approximation hypothesis in corrected Proposition 2.1. The bound
on density is equal to the bound on weight for the infinite-weight targets. -/
def StrongApproximation (Y : Type v) [TopologicalSpace Y] : Prop :=
  ∀ (D : Type u) [TopologicalSpace D] [IsCompletelyMetrizableSpace D],
    Cardinal.lift.{v} (metricDensity D) ≤ Cardinal.lift.{u} (metricDensity Y) →
    ∀ f : D → Y, Continuous f → ∀ R : Set (Y × Y), (∀ y, R ∈ 𝓝 (y,y)) →
      ∃ g : D → Y, IsClosedEmbedding g ∧ (∀ x, (f x,g x) ∈ R) ∧ StrongZ (range g)

private theorem pull_rel {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y] (q : P ≃ₜ Y)
    {R : Set (Y × Y)} (hR : ∀ y, R ∈ 𝓝 (y,y)) (p : P) :
    (fun z : P × P => (q z.1,q z.2)) ⁻¹' R ∈ 𝓝 (p,p) :=
  ((q.continuous.comp continuous_fst).prodMk
     (q.continuous.comp continuous_snd)).continuousAt (hR (q p))

/-- Two distinct eventual even-coordinate values make the approximating
images disjoint. Closedness on the avoiding side supplies the bar in Z-bar. -/
theorem strong_approximation {Y : Type v} [TopologicalSpace Y]
    (H : HilbertCriteria.{u} Y) (hr : MetricExtensor.{0} Y)
    (hs : MetricExtensor.{v} Y) : StrongApproximation.{u,v} Y := by
  let : IsCompletelyMetrizableSpace Y := H.2.1
  let := upgradeIsCompletelyMetrizable Y
  have : Nontrivial Y := not_subsingleton_iff_nontrivial.mp fun h => H.2.2.1 (by infer_instance)
  obtain ⟨a,b,hab⟩ := exists_pair_ne Y
  let q := H.2.2.2.2.some.symm
  intro D _ _ hd f hf R hR
  let := upgradeIsCompletelyMetrizable D
  obtain ⟨e,he⟩ := power_universal H.2.2.2.1 hr H.2.2.1 hd
  obtain ⟨g,hg,close,tail⟩ := power_embedding_rel H.2.2.2.1 a
    (q.symm ∘ f) e (q.symm.continuous.comp hf) he _ (pull_rel q hR)
  have hc := q.isClosedEmbedding.comp hg
  refine ⟨q ∘ g,hc,fun x => ?_,hc.isClosed_range,?_⟩
  · have h : (q (q.symm (f x)),q (g x)) ∈ R := close x
    rwa [q.apply_symm_apply] at h
  intro T hT
  obtain ⟨h,hh,near,avoid⟩ := power_embedding_rel hs b
    q.symm q.symm q.symm.continuous q.symm.isClosedEmbedding _ (pull_rel q hT)
  refine ⟨q ∘ h,q.continuous.comp hh.continuous,fun y => ?_,?_⟩
  · have h' : (q (q.symm y),q (h y)) ∈ T := near y
    rwa [q.apply_symm_apply] at h'
  rw [(q.isClosedEmbedding.comp hh).isClosed_range.closure_eq]
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,rfl⟩ ⟨x,heq⟩
  have he' : g x = h y := q.injective heq
  obtain ⟨n,hn,hn'⟩ := ((tail x).and (avoid y)).exists
  rw [he'] at hn
  exact hab (hn.symm.trans hn')

#print axioms strong_approximation
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
