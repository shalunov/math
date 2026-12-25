module
public import IU1183BOne
public import IU1183SliceMove
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

namespace Collapse
variable {Y : Type u} [MetricSpace Y]

/-- A controlled homeomorphism into the collapsed space, with *exact*
values on the entire upper slice. Its inverse has the required base control. -/
theorem place_over (h : RecognitionData.{w} Y) (m : LocalMotion Y) (n : PairMotion Y)
    (R : Set (Y × Y)) (hR : ∀ y, R ∈ 𝓝 (y,y)) :
    let E := BoundaryHilbert Y
    ∃ g : Y × E → Y, IsClosedEmbedding g ∧ StrongZ (range g) ∧
      RelativeCollapse (range g) E ∧
      ∃ Φ : (Y × MetricCone E) ≃ₜ Space (range g) E,
        (∀ p, Φ (upper Y E p) = base (range g) E (g p)) ∧
        (∀ z, (pr z,(Φ.symm z).1) ∈ R) := by
  let E := BoundaryHilbert Y
  obtain ⟨S,ds,two⟩ := diagonal_two_steps R hR
  have rev : ∀ y, Prod.swap ⁻¹' S ∈ 𝓝 (y,y) :=
    fun y => continuous_swap.continuousAt (ds y)
  obtain ⟨g,T,hg,hk,he,hc,_⟩ := h.place n _ rev
  let K := range g
  let : Nonempty Y := h.1.1
  have rc := relative_collapse h m hk (range_nonempty g)
  let B := Space K E
  let F : B × B → Y × Y := fun z => (pr z.2,pr z.1)
  have cF : Continuous F := (continuous_pr.comp continuous_snd).prodMk
    (continuous_pr.comp continuous_fst)
  obtain ⟨e,ec,ef⟩ := rc.2 (F ⁻¹' S) (fun z => cF.continuousAt (ds _))
  let Φ := T.trans e
  refine ⟨g,hg,hk,rc,Φ,?_,?_⟩
  · intro p
    change e (T (upper Y E p)) = _
    rw [he,ef (show (g p,coneVertex E) ∈ {p : Y × MetricCone E | p.2.val.1 = 0} from rfl)]
    exact (base_pr _ (mem_range_self p)).symm
  · intro z
    obtain ⟨a,rfl⟩ := Φ.surjective z
    rw [Φ.symm_apply_apply]
    exact two _ (T a).1 _ (ec (T a)) (hc a)

#print axioms place_over
end Collapse
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

